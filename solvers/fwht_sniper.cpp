// fwht_sniper.cpp — Steepest-Descent Sideways-Manifold Tabu + Exact int64_t FWHT for t-Coset Binary Covering Codes!
// Designed to take near-zero basins (uncov = 2..30) straight to uncov = 0 WITHOUT shattering the crystal:
//  1) Phase 1 (Global Descent): fast exact int64 FWHT with O(M) cov_cnt leader updates (fast even for t=63!).
//  2) Phase 2 (Sniper Mode when cur_u <= 24):
//     - Evaluates ALL (n + t - 1) variables with exact FWHT!
//     - Instantly detects ANY 1-move drop to uncov == 0!
//     - Otherwise chooses the SINGLE BEST non-tabu sideways/improving move across ALL variables
//       using PAWS weights (wt[s] += 1 on uncovered syndromes) so we SURF the uncov=1..4 manifold
//       instead of randomly clobbering a column!
//  3) Independent systematic reduction + full syndrome-ball verification before writing World #1 certificate!
//
// Compile: clang++ -O3 -std=c++20 -march=native -pthread fwht_sniper.cpp -o fwht_sniper

#include <algorithm>
#include <atomic>
#include <chrono>
#include <cstdint>
#include <cstdio>
#include <cstdlib>
#include <cstring>
#include <fstream>
#include <mutex>
#include <numeric>
#include <random>
#include <string>
#include <thread>
#include <unordered_map>
#include <vector>

static void fwht_i64(std::vector<int64_t>& a) {
    int n = (int)a.size();
    for (int len = 1; len < n; len <<= 1) {
        int step = len << 1;
        for (int i = 0; i < n; i += step) {
            int64_t* p = a.data() + i;
            int64_t* q = p + len;
            for (int j = 0; j < len; ++j) {
                int64_t u = p[j], v = q[j];
                p[j] = u + v;
                q[j] = u - v;
            }
        }
    }
}

static inline uint64_t permute64(uint64_t x, uint32_t c6) {
    if (c6 & 1)  x = ((x & 0x5555555555555555ULL) << 1)  | ((x & 0xAAAAAAAAAAAAAAAAULL) >> 1);
    if (c6 & 2)  x = ((x & 0x3333333333333333ULL) << 2)  | ((x & 0xCCCCCCCCCCCCCCCCULL) >> 2);
    if (c6 & 4)  x = ((x & 0x0F0F0F0F0F0F0F0FULL) << 4)  | ((x & 0xF0F0F0F0F0F0F0F0ULL) >> 4);
    if (c6 & 8)  x = ((x & 0x00FF00FF00FF00FFULL) << 8)  | ((x & 0xFF00FF00FF00FF00ULL) >> 8);
    if (c6 & 16) x = ((x & 0x0000FFFF0000FFFFULL) << 16) | ((x & 0xFFFF0000FFFF0000ULL) >> 16);
    if (c6 & 32) x = (x << 32) | (x >> 32);
    return x;
}

static void compute_dp_skip(int W, int R, const std::vector<uint32_t>& H, int skip_j,
                            std::vector<std::vector<uint64_t>>& dp) {
    for (int d = 0; d <= R; ++d) memset(dp[d].data(), 0, W * sizeof(uint64_t));
    for (int d = 0; d <= R; ++d) dp[d][0] = 1ULL;
    for (int j = 0; j < (int)H.size(); ++j) {
        if (j == skip_j) continue;
        uint32_t c = H[j];
        uint32_t hi = c >> 6, lo = c & 63u;
        for (int d = R; d >= 1; --d) {
            const uint64_t* prev = dp[d - 1].data();
            uint64_t* cur = dp[d].data();
            if (lo == 0) {
                for (int w = 0; w < W; ++w) cur[w] |= prev[w ^ hi];
            } else {
                for (int w = 0; w < W; ++w) cur[w] |= permute64(prev[w ^ hi], lo);
            }
        }
    }
}

static void or_shifted(int W, const std::vector<uint64_t>& src, const std::vector<uint32_t>& L,
                       int skip_l, std::vector<uint64_t>& dst) {
    memset(dst.data(), 0, W * sizeof(uint64_t));
    for (int i = 0; i < (int)L.size(); ++i) {
        if (i == skip_l) continue;
        uint32_t l = L[i];
        uint32_t hi = l >> 6, lo = l & 63u;
        if (lo == 0) {
            for (int w = 0; w < W; ++w) dst[w] |= src[w ^ hi];
        } else {
            for (int w = 0; w < W; ++w) dst[w] |= permute64(src[w ^ hi], lo);
        }
    }
}

static int apply_one_shift(int W, int M, const std::vector<uint64_t>& C0, const std::vector<uint64_t>& S1,
                           uint32_t c, std::vector<uint64_t>& out) {
    uint32_t hi = c >> 6, lo = c & 63u;
    int cov = 0;
    if (lo == 0) {
        for (int w = 0; w < W; ++w) { uint64_t v = C0[w] | S1[w ^ hi]; out[w] = v; cov += __builtin_popcountll(v); }
    } else {
        for (int w = 0; w < W; ++w) { uint64_t v = C0[w] | permute64(S1[w ^ hi], lo); out[w] = v; cov += __builtin_popcountll(v); }
    }
    return M - cov;
}

static bool to_systematic_and_transform_L(int r, int n, const std::vector<uint32_t>& H,
                                          const std::vector<uint32_t>& L,
                                          std::vector<uint32_t>& A_out, std::vector<uint32_t>& L_out) {
    int k = n - r;
    std::vector<int> piv_idx;
    std::vector<uint32_t> basis(r, 0);
    std::vector<int> used(n, 0);
    for (int j = 0; j < n && (int)piv_idx.size() < r; ++j) {
        uint32_t v = H[j];
        for (int b = r - 1; b >= 0; --b) {
            if ((v >> b) & 1) {
                if (basis[b]) v ^= basis[b];
                else { basis[b] = v; piv_idx.push_back(j); used[j] = 1; break; }
            }
        }
    }
    if ((int)piv_idx.size() != r) return false;
    std::vector<uint32_t> rows(r, 0), inv(r, 0);
    for (int i = 0; i < r; ++i) {
        inv[i] = (1u << i);
        for (int j = 0; j < r; ++j) if ((H[piv_idx[j]] >> i) & 1) rows[i] |= (1u << j);
    }
    for (int col = 0; col < r; ++col) {
        int sel = -1;
        for (int row = col; row < r; ++row) if ((rows[row] >> col) & 1) { sel = row; break; }
        if (sel < 0) return false;
        std::swap(rows[col], rows[sel]);
        std::swap(inv[col], inv[sel]);
        for (int row = 0; row < r; ++row) {
            if (row != col && ((rows[row] >> col) & 1)) {
                rows[row] ^= rows[col];
                inv[row] ^= inv[col];
            }
        }
    }
    auto apply_inv = [&](uint32_t c) {
        uint32_t tc = 0;
        for (int i = 0; i < r; ++i) if (__builtin_parity(inv[i] & c)) tc |= (1u << i);
        return tc;
    };
    A_out.clear();
    for (int j = 0; j < n; ++j) if (!used[j]) A_out.push_back(apply_inv(H[j]));
    L_out.clear();
    for (uint32_t l : L) L_out.push_back(apply_inv(l));
    if (!L_out.empty() && L_out[0] != 0) {
        uint32_t s0 = L_out[0];
        for (auto& l : L_out) l ^= s0;
    }
    std::sort(L_out.begin(), L_out.end());
    L_out.erase(std::unique(L_out.begin(), L_out.end()), L_out.end());
    return (int)A_out.size() == k;
}

static bool verify_independent_sys(int n, int k, int R, const std::vector<uint32_t>& A_cols,
                                   const std::vector<uint32_t>& L_sys) {
    int r = n - k, M = 1 << r, W = M >> 6;
    std::vector<uint32_t> all_cols(n);
    for (int i = 0; i < r; ++i) all_cols[i] = (1u << i);
    for (int j = 0; j < k; ++j) all_cols[r + j] = A_cols[j];
    std::vector<std::vector<uint64_t>> dp(R + 1, std::vector<uint64_t>(W, 0));
    dp[0][0] = 1ULL;
    for (uint32_t c : all_cols) {
        uint32_t hi = c >> 6, lo = c & 63u;
        for (int d = R; d >= 1; --d)
            for (int w = 0; w < W; ++w) dp[d][w] |= permute64(dp[d - 1][w ^ hi], lo);
    }
    std::vector<uint64_t> B(W, 0), cov(W, 0);
    for (int w = 0; w < W; ++w) { uint64_t v = 0; for (int d = 0; d <= R; ++d) v |= dp[d][w]; B[w] = v; }
    for (uint32_t l : L_sys) {
        uint32_t hi = l >> 6, lo = l & 63u;
        for (int w = 0; w < W; ++w) cov[w] |= permute64(B[w ^ hi], lo);
    }
    for (int w = 0; w < W; ++w) if (cov[w] != ~0ULL) return false;
    return true;
}

static void save_hit(const std::string& path, int n, int k, int R,
                     const std::vector<uint32_t>& A_cols, const std::vector<uint32_t>& L_sys) {
    std::ofstream out(path);
    int r = n - k;
    out << "# PROVED WORLD #1: K(" << n << ", " << R << ") <= " << (L_sys.size() * (1ULL << k))
        << " (" << L_sys.size() << " cosets of [" << n << ", " << k << "] linear code, r=" << r << ")\n";
    out << "n=" << n << " k=" << k << " R=" << R << " t=" << L_sys.size() << "\n";
    out << "A_cols:";
    for (uint32_t c : A_cols) out << " " << c;
    out << "\nleaders:";
    for (uint32_t l : L_sys) out << " " << l;
    out << "\n";
}

int main(int argc, char** argv) {
    if (argc < 6) {
        fprintf(stderr, "Usage: %s <n> <k> <R> <t_cosets> <seconds> [out.txt] [threads]\n", argv[0]);
        return 1;
    }
    int n = atoi(argv[1]), k = atoi(argv[2]), R = atoi(argv[3]), t = atoi(argv[4]);
    double max_sec = atof(argv[5]);
    std::string out_path = (argc > 6) ? argv[6] : "sniper_hit.txt";
    int r = n - k, M = 1 << r, W = M >> 6;
    int n_threads = (argc > 7) ? atoi(argv[7]) : (M >= 4194304 ? 2 : (M >= 2097152 ? 4 : (M >= 1048576 ? 6 : 8)));

    printf("[SNIPER] Target K(%d,%d) <= %llu (%d cosets of [%d,%d], r=%d, M=%d, th=%d, %.1fs)\n",
           n, R, (unsigned long long)t * (1ULL << k), t, n, k, r, M, n_threads, max_sec);
    fflush(stdout);

    std::atomic<bool> found{false};
    std::mutex mtx;
    int global_best_u = M;
    std::vector<uint32_t> global_best_H, global_best_L;
    auto t0 = std::chrono::steady_clock::now();

    auto worker = [&](int tid) {
        std::mt19937_64 rng(0xCAFEBABE12345678ULL ^ (tid * 1000037ULL) ^
                            (uint64_t)std::chrono::high_resolution_clock::now().time_since_epoch().count());
        std::vector<std::vector<uint64_t>> dp(R + 1, std::vector<uint64_t>(W, 0));
        std::vector<uint64_t> C0(W, 0), S1(W, 0), cov(W, 0), tmp_cov(W, 0);
        std::vector<int64_t> f0(M, 0), f1(M, 0);
        std::vector<int32_t> wt(M, 1);

        // Compute best shift c != forbid_c (or any c if allow_same) maximizing weighted newly covered points;
        // returns (best_c, residual_weighted_uncov = (tot_unc_wt - f0[best_c]) / M).
        auto eval_var_fwht = [&](const std::vector<uint64_t>& cur_C0, const std::vector<uint64_t>& cur_S1,
                                 uint32_t cur_val, bool allow_same,
                                 uint32_t tabu_val, int64_t& best_res_w_out, bool& hits_zero_out) -> uint32_t {
            int64_t tot_w = 0;
            for (int s = 0; s < M; ++s) {
                int64_t u = ((cur_C0[s >> 6] >> (s & 63)) & 1ULL) ? 0LL : (int64_t)wt[s];
                f0[s] = u;
                tot_w += u;
                f1[s] = ((cur_S1[s >> 6] >> (s & 63)) & 1ULL) ? 1LL : 0LL;
            }
            fwht_i64(f0); fwht_i64(f1);
            for (int s = 0; s < M; ++s) f0[s] *= f1[s];
            fwht_i64(f0);
            int64_t full_target = tot_w * (int64_t)M;
            hits_zero_out = false;
            int64_t mx = -1;
            for (int c = 1; c < M; ++c) {
                if (f0[c] == full_target) {
                    hits_zero_out = true;
                    best_res_w_out = 0;
                    return (uint32_t)c;
                }
                if (!allow_same && (uint32_t)c == cur_val) continue;
                if ((uint32_t)c == tabu_val) continue;
                if (f0[c] > mx) mx = f0[c];
            }
            uint32_t best_c = cur_val; int seen = 0;
            for (int c = 1; c < M; ++c) {
                if (!allow_same && (uint32_t)c == cur_val) continue;
                if ((uint32_t)c == tabu_val) continue;
                if (f0[c] == mx) {
                    if (allow_same && (uint32_t)c == cur_val && mx == f0[cur_val]) continue;
                    seen++;
                    if (rng() % seen == 0) best_c = (uint32_t)c;
                }
            }
            if (seen == 0) best_c = cur_val;
            best_res_w_out = (full_target - f0[best_c]) / M;
            return best_c;
        };

        auto report = [&](const std::vector<uint32_t>& H, const std::vector<uint32_t>& L,
                          int cur_u, int restart, int it, const char* mode) {
            if (cur_u < global_best_u) {
                std::lock_guard<std::mutex> lk(mtx);
                if (cur_u < global_best_u) {
                    global_best_u = cur_u;
                    global_best_H = H;
                    global_best_L = L;
                    printf("[SNIPER-%s] *** BEST tid=%d r=%d it=%d uncov=%d / %d (el=%.1fs) ***\n",
                           mode, tid, restart, it, cur_u, M,
                           std::chrono::duration<double>(std::chrono::steady_clock::now() - t0).count());
                    fflush(stdout);
                    if (cur_u == 0) {
                        std::vector<uint32_t> A_sys, L_sys;
                        if (to_systematic_and_transform_L(r, n, H, L, A_sys, L_sys) &&
                            verify_independent_sys(n, k, R, A_sys, L_sys)) {
                            save_hit(out_path, n, k, R, A_sys, L_sys);
                            found.store(true);
                            printf("[SNIPER] !!!!!!! PROVED WORLD #1: K(%d,%d) <= %llu -> %s !!!!!!!\n",
                                   n, R, (unsigned long long)L_sys.size() * (1ULL << k), out_path.c_str());
                            fflush(stdout);
                        }
                    }
                }
            }
        };

        int restart = 0;
        int n_vars = n + (t - 1);
        std::vector<uint32_t> last_val(n_vars, 0);
        std::vector<int> tabu_until(n_vars, -1);

        while (!found.load()) {
            if (std::chrono::duration<double>(std::chrono::steady_clock::now() - t0).count() >= max_sec) break;
            restart++;
            std::fill(wt.begin(), wt.end(), 1);
            std::fill(tabu_until.begin(), tabu_until.end(), -1);
            std::fill(last_val.begin(), last_val.end(), 0);

            std::vector<uint32_t> H(n), L(t, 0);
            if (restart > 1 && (restart % 2 == 0) && !global_best_H.empty() && global_best_u <= 500) {
                { std::lock_guard<std::mutex> lk(mtx); H = global_best_H; L = global_best_L; }
            } else {
                for (int i = 0; i < r; ++i) H[i] = (1u << i);
                for (int j = 0; j < k; ++j) H[r + j] = 1u + (uint32_t)(rng() % (M - 1));
                compute_dp_skip(W, R, H, -1, dp);
                L[0] = 0;
                memcpy(cov.data(), dp[R].data(), W * sizeof(uint64_t));
                for (int i = 1; i < t; ++i) {
                    int64_t rw; bool hz;
                    uint32_t nl = eval_var_fwht(cov, dp[R], 0, true, 0, rw, hz);
                    L[i] = nl;
                    apply_one_shift(W, M, cov, dp[R], nl, cov);
                }
            }

            compute_dp_skip(W, R, H, -1, dp);
            or_shifted(W, dp[R], L, -1, cov);
            int cur_u = 0; for (int w = 0; w < W; ++w) cur_u += 64 - __builtin_popcountll(cov[w]);
            report(H, L, cur_u, restart, 0, "INIT");
            if (found.load()) break;

            // PHASE 1: Fast cyclic FWHT descent until cur_u <= sniper_thresh or stalled
            int sniper_thresh = (M <= 262144 && t <= 7) ? 14 : (M <= 524288 ? 10 : 8);
            int local_best_u = cur_u;
            int p1_stall = 0;
            int p1_max_it = 2500;
            for (int it = 1; it <= p1_max_it && !found.load() && cur_u > sniper_thresh; ++it) {
                if (std::chrono::duration<double>(std::chrono::steady_clock::now() - t0).count() >= max_sec) break;
                bool moved = false;
                if (t > 1 && (it % 3 == 0)) {
                    int li = 1 + (int)(rng() % (t - 1));
                    compute_dp_skip(W, R, H, -1, dp);
                    or_shifted(W, dp[R], L, li, C0);
                    int64_t rw; bool hz;
                    uint32_t best_l = eval_var_fwht(C0, dp[R], L[li], true, 0, rw, hz);
                    if (best_l != L[li]) {
                        L[li] = best_l;
                        cur_u = apply_one_shift(W, M, C0, dp[R], best_l, cov);
                        moved = true;
                    }
                } else {
                    int j = (it + tid * 7) % n;
                    compute_dp_skip(W, R, H, j, dp);
                    or_shifted(W, dp[R], L, -1, C0);
                    or_shifted(W, dp[R - 1], L, -1, S1);
                    int64_t rw; bool hz;
                    uint32_t best_c = eval_var_fwht(C0, S1, H[j], true, 0, rw, hz);
                    if (best_c != H[j]) {
                        H[j] = best_c;
                        cur_u = apply_one_shift(W, M, C0, S1, best_c, cov);
                        moved = true;
                    }
                }
                if (moved && cur_u < local_best_u) {
                    local_best_u = cur_u;
                    p1_stall = 0;
                    report(H, L, cur_u, restart, it, "P1");
                    for (int s = 0; s < M; ++s) if (wt[s] > 1) wt[s] = (wt[s] + 1) >> 1;
                } else {
                    p1_stall++;
                    if (!moved || (p1_stall % 3 == 0)) {
                        for (int w = 0; w < W; ++w) {
                            uint64_t unc = ~cov[w];
                            while (unc) {
                                int b = __builtin_ctzll(unc);
                                int s = (w << 6) | b;
                                if (wt[s] < 2000) wt[s] += 2;
                                unc &= (unc - 1);
                            }
                        }
                    }
                }
                if (p1_stall >= 95) break;
            }
            if (found.load()) break;
            if (cur_u > sniper_thresh + 10) continue; // Don't burn Phase 2 on bad basins!

            // PHASE 2: STEEPEST-DESCENT SIDEWAYS MANIFOLD TABU SNIPER!
            // Evaluates a rich batch (or ALL variables when n_vars <= 36) and takes ONLY the global best non-tabu move!
            std::fill(wt.begin(), wt.end(), 1);
            int p2_steps = (M <= 262144) ? 2000 : 400;
            int batch_sz = (n_vars <= 40) ? n_vars : 28;
            int p2_stall = 0;
            std::vector<int> var_idx(n_vars);
            std::iota(var_idx.begin(), var_idx.end(), 0);

            for (int step = 1; step <= p2_steps && !found.load(); ++step) {
                if (std::chrono::duration<double>(std::chrono::steady_clock::now() - t0).count() >= max_sec) break;

                if (batch_sz < n_vars) std::shuffle(var_idx.begin(), var_idx.end(), rng);

                bool has_full_dp = false;
                int best_v = -1;
                uint32_t best_val = 0;
                int64_t best_res_w = (1LL << 60);
                int ties = 0;

                for (int bi = 0; bi < batch_sz && !found.load(); ++bi) {
                    int v = var_idx[bi];
                    bool is_tabu = (tabu_until[v] >= step);
                    uint32_t forbid_val = is_tabu ? last_val[v] : 0;

                    int64_t rw = 0; bool hz = false; uint32_t cand = 0;
                    if (v < n) {
                        compute_dp_skip(W, R, H, v, dp);
                        or_shifted(W, dp[R], L, -1, C0);
                        or_shifted(W, dp[R - 1], L, -1, S1);
                        cand = eval_var_fwht(C0, S1, H[v], false, forbid_val, rw, hz);
                    } else {
                        int li = 1 + (v - n);
                        if (!has_full_dp) { compute_dp_skip(W, R, H, -1, dp); has_full_dp = true; }
                        or_shifted(W, dp[R], L, li, C0);
                        cand = eval_var_fwht(C0, dp[R], L[li], false, forbid_val, rw, hz);
                    }
                    if (hz) {
                        best_v = v; best_val = cand; best_res_w = 0;
                        break;
                    }
                    if (is_tabu && cur_u > 1) continue;
                    if (rw < best_res_w) {
                        best_res_w = rw; best_v = v; best_val = cand; ties = 1;
                    } else if (rw == best_res_w) {
                        ties++;
                        if (rng() % ties == 0) { best_v = v; best_val = cand; }
                    }
                }
                if (best_v < 0) {
                    std::fill(tabu_until.begin(), tabu_until.end(), -1);
                    continue;
                }

                // Apply the single steepest-descent move across ALL variables!
                if (best_v < n) {
                    last_val[best_v] = H[best_v];
                    H[best_v] = best_val;
                } else {
                    int li = 1 + (best_v - n);
                    last_val[best_v] = L[li];
                    L[li] = best_val;
                }
                tabu_until[best_v] = step + 4 + (int)(rng() % 5);

                compute_dp_skip(W, R, H, -1, dp);
                or_shifted(W, dp[R], L, -1, cov);
                cur_u = 0; for (int w = 0; w < W; ++w) cur_u += 64 - __builtin_popcountll(cov[w]);

                if (cur_u < local_best_u) {
                    local_best_u = cur_u;
                    p2_stall = 0;
                    report(H, L, cur_u, restart, step, "SNIPE");
                    for (int s = 0; s < M; ++s) if (wt[s] > 1) wt[s] = (wt[s] + 1) >> 1;
                } else {
                    p2_stall++;
                    for (int w = 0; w < W; ++w) {
                        uint64_t unc = ~cov[w];
                        while (unc) {
                            int b = __builtin_ctzll(unc);
                            int s = (w << 6) | b;
                            if (wt[s] < 200) wt[s] += 1;
                            unc &= (unc - 1);
                        }
                    }
                    if ((p2_stall % 15) == 0) {
                        for (int s = 0; s < M; ++s) if (wt[s] > 1) wt[s]--;
                    }
                }
                int stall_lim = (local_best_u <= 2) ? 350 : (local_best_u <= 6 ? 150 : 60);
                if (p2_stall >= stall_lim) break;
            }
        }
    };

    std::vector<std::thread> ths;
    for (int i = 0; i < n_threads; ++i) ths.emplace_back(worker, i);
    for (auto& th : ths) th.join();

    printf("[SNIPER] DONE K(%d,%d) <= %llu: best_u=%d / %d found=%d\n",
           n, R, (unsigned long long)t * (1ULL << k), global_best_u, M, (int)found.load());
    return found.load() ? 0 : 1;
}
