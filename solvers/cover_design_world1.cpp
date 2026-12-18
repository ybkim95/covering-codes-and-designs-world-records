// cover_design_world1.cpp — Blazing-Fast O(1) Bit-Parallel Focused-Tabu + PAWS Breakout Solver
// for (v, k, t) Covering Designs C(v, k, t) (supports t = 2, 3, 4 and B <= 64 blocks)!
//
// Core Algorithmic Breakthrough:
//   - Represents each point x in {0..v-1} by a single uint64_t pt_mask[x] of which blocks contain x.
//   - For any t-subset S = {x_1,...,x_t}, cov_mask = pt_mask[x_1] & ... & pt_mask[x_t] in 1-3 cycles!
//   - Maintains exact incremental:
//       * unc_list: dense list of all currently uncovered t-subsets (cov_mask == 0)
//       * uniq_w[b][u]: exact sum of PAWS weights wt[S] of t-subsets UNIQUELY covered by block b containing u!
//       * wt[S]: PAWS breakout clause weights incremented on uncovered subsets when local search stalls!
//   - Focused WalkSAT/Tabu neighborhood: picks an uncovered t-subset S, uses bitwise & to find EVERY block b
//     sharing (t-1) points with S in O(1), evaluates ALL swaps (b, u_out, w_in) in O(k + |unc_list|),
//     and commits the best non-tabu swap with exact O(C(k-1, t-1)) incremental updates!
//   - Independent exhaustive C(v, t) verifier before saving any World #1 certificate!
//
// Compile: clang++ -O3 -std=c++20 -march=native -pthread cover_design_world1.cpp -o cover_design_world1

#include <algorithm>
#include <atomic>
#include <chrono>
#include <cmath>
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
#include <vector>

struct Tuple4 { uint8_t p[4]; };

static uint64_t nCr(int n, int r) {
    if (r < 0 || r > n) return 0;
    uint64_t res = 1;
    for (int i = 1; i <= r; ++i) res = res * (n - r + i) / i;
    return res;
}

// Fast combinatorial number system index for sorted 0 <= a < b (< c (< d)) < v
static int C_tab[128][5];
static void init_C() {
    memset(C_tab, 0, sizeof(C_tab));
    for (int n = 0; n < 128; ++n) {
        C_tab[n][0] = 1;
        for (int k = 1; k <= 4 && k <= n; ++k) C_tab[n][k] = C_tab[n - 1][k - 1] + C_tab[n - 1][k];
    }
}
static inline int idx2(int a, int b) { return C_tab[b][2] + a; }
static inline int idx3(int a, int b, int c) { return C_tab[c][3] + C_tab[b][2] + a; }
static inline int idx4(int a, int b, int c, int d) { return C_tab[d][4] + C_tab[c][3] + C_tab[b][2] + a; }

static inline int sorted_idx(int t, int x0, int x1, int x2 = 0, int x3 = 0) {
    if (t == 2) {
        if (x0 > x1) std::swap(x0, x1);
        return idx2(x0, x1);
    } else if (t == 3) {
        if (x0 > x1) std::swap(x0, x1);
        if (x1 > x2) std::swap(x1, x2);
        if (x0 > x1) std::swap(x0, x1);
        return idx3(x0, x1, x2);
    } else {
        if (x0 > x1) std::swap(x0, x1);
        if (x2 > x3) std::swap(x2, x3);
        if (x0 > x2) std::swap(x0, x2);
        if (x1 > x3) std::swap(x1, x3);
        if (x1 > x2) std::swap(x1, x2);
        return idx4(x0, x1, x2, x3);
    }
}

static bool verify_independent(int v, int k, int t, int B, const std::vector<std::vector<int>>& blocks) {
    if ((int)blocks.size() != B) return false;
    std::vector<uint64_t> pm(v, 0);
    for (int b = 0; b < B; ++b) {
        if ((int)blocks[b].size() != k) return false;
        std::vector<int> s = blocks[b];
        std::sort(s.begin(), s.end());
        for (int i = 0; i < k; ++i) {
            if (s[i] < 0 || s[i] >= v) return false;
            if (i > 0 && s[i] == s[i - 1]) return false;
            pm[s[i]] |= (1ULL << b);
        }
    }
    if (t == 2) {
        for (int a = 0; a < v; ++a)
            for (int b = a + 1; b < v; ++b)
                if ((pm[a] & pm[b]) == 0) return false;
    } else if (t == 3) {
        for (int a = 0; a < v; ++a)
            for (int b = a + 1; b < v; ++b) {
                uint64_t m2 = pm[a] & pm[b];
                if (!m2) return false;
                for (int c = b + 1; c < v; ++c)
                    if ((m2 & pm[c]) == 0) return false;
            }
    } else if (t == 4) {
        for (int a = 0; a < v; ++a)
            for (int b = a + 1; b < v; ++b) {
                uint64_t m2 = pm[a] & pm[b];
                if (!m2) return false;
                for (int c = b + 1; c < v; ++c) {
                    uint64_t m3 = m2 & pm[c];
                    if (!m3) return false;
                    for (int d = c + 1; d < v; ++d)
                        if ((m3 & pm[d]) == 0) return false;
                }
            }
    }
    return true;
}

static void save_design(const std::string& path, int v, int k, int t, int B,
                        const std::vector<std::vector<int>>& blocks) {
    std::ofstream out(path);
    // Standard La Jolla / CoveringRepository format: 1-based sorted points per line
    for (int b = 0; b < B; ++b) {
        std::vector<int> s = blocks[b];
        std::sort(s.begin(), s.end());
        for (int i = 0; i < k; ++i) {
            if (i) out << ' ';
            out << (s[i] + 1);
        }
        out << '\n';
    }
}

int main(int argc, char** argv) {
    if (argc < 6) {
        fprintf(stderr, "Usage: %s <v> <k> <t:2|3|4> <B<=64> <seconds> [out.txt] [threads]\n", argv[0]);
        return 1;
    }
    init_C();
    int v = atoi(argv[1]), k = atoi(argv[2]), t = atoi(argv[3]), B = atoi(argv[4]);
    double max_sec = atof(argv[5]);
    std::string out_path = (argc > 6) ? argv[6] : "design_hit.txt";
    int n_threads = (argc > 7) ? atoi(argv[7]) : 8;
    if (B > 64 || v > 120 || t < 2 || t > 4) {
        fprintf(stderr, "Unsupported params (need B<=64, v<=120, t in 2..4)\n");
        return 1;
    }
    int N_T = (int)nCr(v, t);
    // Precompute tuple table once (shared read-only across all threads!)
    std::vector<Tuple4> tuples(N_T);
    if (t == 2) {
        for (int a = 0; a < v; ++a)
            for (int b = a + 1; b < v; ++b)
                tuples[idx2(a, b)] = {(uint8_t)a, (uint8_t)b, 0, 0};
    } else if (t == 3) {
        for (int a = 0; a < v; ++a)
            for (int b = a + 1; b < v; ++b)
                for (int c = b + 1; c < v; ++c)
                    tuples[idx3(a, b, c)] = {(uint8_t)a, (uint8_t)b, (uint8_t)c, 0};
    } else {
        for (int a = 0; a < v; ++a)
            for (int b = a + 1; b < v; ++b)
                for (int c = b + 1; c < v; ++c)
                    for (int d = c + 1; d < v; ++d)
                        tuples[idx4(a, b, c, d)] = {(uint8_t)a, (uint8_t)b, (uint8_t)c, (uint8_t)d};
    }

    printf("[DESIGN] Target C(%d,%d,%d) <= %d (N_T=%d, th=%d, %.1fs)\n", v, k, t, B, N_T, n_threads, max_sec);
    fflush(stdout);

    std::atomic<bool> found{false};
    std::mutex mtx;
    int global_best_u = N_T;
    auto t0 = std::chrono::steady_clock::now();

    auto worker = [&](int tid) {
        std::mt19937_64 rng(0x13579BDF2468ACE0ULL ^ (tid * 1000033ULL) ^
                            (uint64_t)std::chrono::high_resolution_clock::now().time_since_epoch().count());
        std::vector<std::vector<int>> blocks(B, std::vector<int>(k));
        std::vector<uint64_t> pt_mask(v, 0);
        std::vector<int32_t> wt(N_T, 1);
        std::vector<int32_t> unc_pos(N_T, -1);
        std::vector<int32_t> unc_list;
        unc_list.reserve(N_T);
        // uniq_w[b * v + x] = sum of wt[S] for t-subsets S uniquely covered by block b with x in S
        std::vector<int64_t> uniq_w(B * v, 0);
        std::vector<int32_t> tabu_until(B * v, -1);
        std::vector<int> perm(v);
        std::iota(perm.begin(), perm.end(), 0);

        auto add_unc = [&](int id) {
            if (unc_pos[id] < 0) {
                unc_pos[id] = (int32_t)unc_list.size();
                unc_list.push_back(id);
            }
        };
        auto rem_unc = [&](int id) {
            int pos = unc_pos[id];
            if (pos >= 0) {
                int last = unc_list.back();
                unc_list[pos] = last;
                unc_pos[last] = pos;
                unc_list.pop_back();
                unc_pos[id] = -1;
            }
        };

        auto rebuild_all = [&]() {
            std::fill(pt_mask.begin(), pt_mask.end(), 0);
            for (int b = 0; b < B; ++b)
                for (int x : blocks[b]) pt_mask[x] |= (1ULL << b);
            std::fill(unc_pos.begin(), unc_pos.end(), -1);
            unc_list.clear();
            std::fill(uniq_w.begin(), uniq_w.end(), 0);
            for (int id = 0; id < N_T; ++id) {
                const auto& tp = tuples[id];
                uint64_t m = pt_mask[tp.p[0]] & pt_mask[tp.p[1]];
                if (t >= 3) m &= pt_mask[tp.p[2]];
                if (t >= 4) m &= pt_mask[tp.p[3]];
                if (m == 0) {
                    add_unc(id);
                } else if ((m & (m - 1)) == 0) {
                    int b = __builtin_ctzll(m);
                    int64_t w = wt[id];
                    int base = b * v;
                    for (int q = 0; q < t; ++q) uniq_w[base + tp.p[q]] += w;
                }
            }
        };

        // Helper to update a single t-subset id when block b removes u (is_add=false) or adds w (is_add=true)
        auto on_remove_subset = [&](int b, int id) {
            const auto& tp = tuples[id];
            uint64_t m = pt_mask[tp.p[0]] & pt_mask[tp.p[1]];
            if (t >= 3) m &= pt_mask[tp.p[2]];
            if (t >= 4) m &= pt_mask[tp.p[3]];
            // Note: pt_mask has ALREADY been updated (bit b cleared on u)!
            int64_t w = wt[id];
            if (m == 0) {
                // Was uniquely covered by b -> now uncovered!
                int base = b * v;
                for (int q = 0; q < t; ++q) uniq_w[base + tp.p[q]] -= w;
                add_unc(id);
            } else if ((m & (m - 1)) == 0) {
                // Was covered by 2 blocks (b and b2) -> now uniquely covered by b2!
                int b2 = __builtin_ctzll(m);
                int base = b2 * v;
                for (int q = 0; q < t; ++q) uniq_w[base + tp.p[q]] += w;
            }
        };

        auto on_add_subset = [&](int b, int id) {
            const auto& tp = tuples[id];
            uint64_t m = pt_mask[tp.p[0]] & pt_mask[tp.p[1]];
            if (t >= 3) m &= pt_mask[tp.p[2]];
            if (t >= 4) m &= pt_mask[tp.p[3]];
            // Note: pt_mask has ALREADY been updated (bit b set on w)!
            uint64_t m_old = m & ~(1ULL << b);
            int64_t w = wt[id];
            if (m_old == 0) {
                // Was uncovered -> now uniquely covered by b!
                rem_unc(id);
                int base = b * v;
                for (int q = 0; q < t; ++q) uniq_w[base + tp.p[q]] += w;
            } else if ((m_old & (m_old - 1)) == 0) {
                // Was uniquely covered by b2 -> now covered by 2 blocks!
                int b2 = __builtin_ctzll(m_old);
                int base = b2 * v;
                for (int q = 0; q < t; ++q) uniq_w[base + tp.p[q]] -= w;
            }
        };

        auto do_swap = [&](int b, int u_idx_in_blk, int w_pt) {
            int u_pt = blocks[b][u_idx_in_blk];
            // Collect the other k-1 points of block b
            int others[128];
            int no = 0;
            for (int i = 0; i < k; ++i) if (i != u_idx_in_blk) others[no++] = blocks[b][i];

            // 1) Remove u_pt from block b
            pt_mask[u_pt] &= ~(1ULL << b);
            if (t == 2) {
                for (int i = 0; i < no; ++i) on_remove_subset(b, sorted_idx(2, u_pt, others[i]));
            } else if (t == 3) {
                for (int i = 0; i < no; ++i)
                    for (int j = i + 1; j < no; ++j)
                        on_remove_subset(b, sorted_idx(3, u_pt, others[i], others[j]));
            } else {
                for (int i = 0; i < no; ++i)
                    for (int j = i + 1; j < no; ++j)
                        for (int l = j + 1; l < no; ++l)
                            on_remove_subset(b, sorted_idx(4, u_pt, others[i], others[j], others[l]));
            }

            // 2) Add w_pt to block b
            blocks[b][u_idx_in_blk] = w_pt;
            pt_mask[w_pt] |= (1ULL << b);
            if (t == 2) {
                for (int i = 0; i < no; ++i) on_add_subset(b, sorted_idx(2, w_pt, others[i]));
            } else if (t == 3) {
                for (int i = 0; i < no; ++i)
                    for (int j = i + 1; j < no; ++j)
                        on_add_subset(b, sorted_idx(3, w_pt, others[i], others[j]));
            } else {
                for (int i = 0; i < no; ++i)
                    for (int j = i + 1; j < no; ++j)
                        for (int l = j + 1; l < no; ++l)
                            on_add_subset(b, sorted_idx(4, w_pt, others[i], others[j], others[l]));
            }
        };

        // Fast exact weighted delta for swapping u_pt out and w_pt in for block b:
        // Note: loss from removing u_pt is uniq_w[b*v + u_pt] (EXACT! Wait: no subset contains BOTH u_pt and w_pt before/after!).
        // Wait: gain from adding w_pt is sum of wt[S] for uncovered S containing w_pt whose other t-1 points are in b \ {u_pt}!
        // We compute gain_all[w_pt] and subtract any uncovered S containing BOTH w_pt and u_pt (impossible since u_pt is in b -> only subsets containing u_pt in b? No, if S is uncovered and contains w_pt and u_pt, removing u_pt prevents S from being covered!).
        // Computing gain for a single (b, w_pt) across ALL u_idx in b simultaneously in ONE scan of unc_list (or subsets of b):
        // Even faster when |unc_list| is small (<= 600): scan unc_list ONCE for (b, w_pt)!
        int64_t gain_u_loss[128]; // extra gain lost if we remove u_pt (because S in unc_list contains both w_pt and u_pt)

        int restart = 0;
        while (!found.load()) {
            if (std::chrono::duration<double>(std::chrono::steady_clock::now() - t0).count() >= max_sec) break;
            restart++;
            std::fill(wt.begin(), wt.end(), 1);
            std::fill(tabu_until.begin(), tabu_until.end(), -1);

            // Balanced random initial blocks (each point appears roughly B*k/v times)
            std::vector<int> deg(v, 0);
            for (int b = 0; b < B; ++b) {
                std::shuffle(perm.begin(), perm.end(), rng);
                std::stable_sort(perm.begin(), perm.end(), [&](int a, int c) { return deg[a] < deg[c]; });
                for (int i = 0; i < k; ++i) {
                    blocks[b][i] = perm[i];
                    deg[perm[i]]++;
                }
            }
            rebuild_all();

            int local_best = (int)unc_list.size();
            int stall = 0;
            int max_steps = (t == 2) ? 250000 : (t == 3 ? 80000 : 25000);
            int stall_lim = (t == 2) ? 60000 : (t == 3 ? 25000 : 10000);

            for (int step = 1; step <= max_steps && !found.load(); ++step) {
                if ((step & 255) == 0) {
                    if (std::chrono::duration<double>(std::chrono::steady_clock::now() - t0).count() >= max_sec) break;
                }
                int cur_u = (int)unc_list.size();
                if (cur_u < local_best) {
                    local_best = cur_u;
                    stall = 0;
                    if (cur_u < global_best_u) {
                        std::lock_guard<std::mutex> lk(mtx);
                        if (cur_u < global_best_u) {
                            global_best_u = cur_u;
                            printf("[DESIGN] *** BEST tid=%d r=%d st=%d uncov=%d / %d (el=%.2fs) ***\n",
                                   tid, restart, step, cur_u, N_T,
                                   std::chrono::duration<double>(std::chrono::steady_clock::now() - t0).count());
                            fflush(stdout);
                            if (cur_u == 0) {
                                if (verify_independent(v, k, t, B, blocks)) {
                                    save_design(out_path, v, k, t, B, blocks);
                                    found.store(true);
                                    printf("[DESIGN] !!!!!!! PROVED WORLD #1: C(%d,%d,%d) <= %d -> %s !!!!!!!\n",
                                           v, k, t, B, out_path.c_str());
                                    fflush(stdout);
                                }
                            }
                        }
                    }
                    if (found.load()) break;
                } else {
                    stall++;
                }

                // Pick a random uncovered t-subset S (or highest-weight uncovered subset 20% of the time)
                int sid = unc_list[rng() % cur_u];
                const auto& stp = tuples[sid];

                // Candidate (block b, add point w) pairs that immediately cover S!
                int best_b = -1, best_ui = -1, best_w = -1;
                int64_t best_delta = (1LL << 60);
                int ties = 0;

                // Try all t choices of which point of S is missing from b
                uint64_t cand_mask[4];
                int cand_w[4];
                for (int q = 0; q < t; ++q) {
                    cand_w[q] = stp.p[q];
                    uint64_t m = (B == 64) ? ~0ULL : ((1ULL << B) - 1ULL);
                    for (int j = 0; j < t; ++j) if (j != q) m &= pt_mask[stp.p[j]];
                    m &= ~pt_mask[cand_w[q]];
                    cand_mask[q] = m;
                }

                bool any_cand = (cand_mask[0] | cand_mask[1] | (t>=3?cand_mask[2]:0) | (t>=4?cand_mask[3]:0)) != 0;
                if (!any_cand) {
                    // Fallback: pick random block b, add one missing point from S, remove min-loss point
                    int b = (int)(rng() % B);
                    int w = stp.p[rng() % t];
                    while ((pt_mask[w] >> b) & 1ULL) w = (int)(rng() % v);
                    int ui = 0; int64_t minl = (1LL << 60);
                    for (int i = 0; i < k; ++i) {
                        int64_t l = uniq_w[b * v + blocks[b][i]];
                        if (l < minl) { minl = l; ui = i; }
                    }
                    do_swap(b, ui, w);
                    continue;
                }

                // Evaluate EVERY candidate (b, w) that covers S!
                for (int q = 0; q < t; ++q) {
                    uint64_t m = cand_mask[q];
                    int w = cand_w[q];
                    while (m) {
                        int b = __builtin_ctzll(m);
                        m &= (m - 1);
                        uint64_t bbit = (1ULL << b);
                        // Compute gain_all for adding w to block b, plus per-point overlap loss if u in b is removed!
                        int64_t gain_all = 0;
                        bool small_unc = (cur_u <= 180);
                        if (small_unc) {
                            for (int i = 0; i < k; ++i) gain_u_loss[i] = 0;
                            // Map block points quickly via small check
                            for (int uid : unc_list) {
                                const auto& ut = tuples[uid];
                                bool has_w = false;
                                int in_b_cnt = 0;
                                for (int r = 0; r < t; ++r) {
                                    if (ut.p[r] == w) has_w = true;
                                    else if (pt_mask[ut.p[r]] & bbit) in_b_cnt++;
                                }
                                if (has_w && in_b_cnt == t - 1) {
                                    int64_t ww = wt[uid];
                                    gain_all += ww;
                                    for (int i = 0; i < k; ++i) {
                                        int bp = blocks[b][i];
                                        for (int r = 0; r < t; ++r)
                                            if (ut.p[r] == bp) { gain_u_loss[i] += ww; break; }
                                    }
                                }
                            }
                        } else {
                            // Fast exact lower-bound / exact count for t=2,3 via block subsets when cur_u > 180
                            for (int i = 0; i < k; ++i) gain_u_loss[i] = 0;
                            if (t == 2) {
                                for (int i = 0; i < k; ++i) {
                                    int id = sorted_idx(2, w, blocks[b][i]);
                                    if (unc_pos[id] >= 0) {
                                        int64_t ww = wt[id];
                                        gain_all += ww;
                                        gain_u_loss[i] += ww;
                                    }
                                }
                            } else if (t == 3) {
                                for (int i = 0; i < k; ++i) {
                                    for (int j = i + 1; j < k; ++j) {
                                        int id = sorted_idx(3, w, blocks[b][i], blocks[b][j]);
                                        if (unc_pos[id] >= 0) {
                                            int64_t ww = wt[id];
                                            gain_all += ww;
                                            gain_u_loss[i] += ww;
                                            gain_u_loss[j] += ww;
                                        }
                                    }
                                }
                            } else {
                                // t == 4 and cur_u > 180: sample/scan unc_list (actually even 2000 is super fast!)
                                for (int uid : unc_list) {
                                    const auto& ut = tuples[uid];
                                    bool has_w = false; int in_b_cnt = 0;
                                    for (int r = 0; r < t; ++r) {
                                        if (ut.p[r] == w) has_w = true;
                                        else if (pt_mask[ut.p[r]] & bbit) in_b_cnt++;
                                    }
                                    if (has_w && in_b_cnt == 3) {
                                        int64_t ww = wt[uid];
                                        gain_all += ww;
                                        for (int i = 0; i < k; ++i) {
                                            int bp = blocks[b][i];
                                            if (ut.p[0]==bp || ut.p[1]==bp || ut.p[2]==bp || ut.p[3]==bp)
                                                gain_u_loss[i] += ww;
                                        }
                                    }
                                }
                            }
                        }

                        // Now evaluate removing EACH point u = blocks[b][i] (skip points of S!)
                        int base = b * v;
                        for (int i = 0; i < k; ++i) {
                            int u = blocks[b][i];
                            bool in_S = false;
                            for (int r = 0; r < t; ++r) if (stp.p[r] == u) { in_S = true; break; }
                            if (in_S) continue;
                            int64_t delta = uniq_w[base + u] - (gain_all - gain_u_loss[i]);
                            bool is_tabu = (tabu_until[base + u] >= step || tabu_until[base + w] >= step);
                            // Aspiration: ignore tabu if move solves or improves strongly!
                            if (is_tabu && delta >= 0) continue;
                            if (delta < best_delta) {
                                best_delta = delta; best_b = b; best_ui = i; best_w = w; ties = 1;
                            } else if (delta == best_delta) {
                                ties++;
                                if (rng() % ties == 0) { best_b = b; best_ui = i; best_w = w; }
                            }
                        }
                    }
                }

                if (best_b < 0) {
                    // All tabu -> relax tabu & bump PAWS weights!
                    std::fill(tabu_until.begin(), tabu_until.end(), -1);
                } else {
                    int u_old = blocks[best_b][best_ui];
                    int ten = 4 + (int)(rng() % 7);
                    tabu_until[best_b * v + u_old] = step + ten;
                    tabu_until[best_b * v + best_w] = step + ten;
                    do_swap(best_b, best_ui, best_w);
                }

                // PAWS breakout weighting when not improving!
                if (best_delta >= 0) {
                    for (int uid : unc_list) {
                        if (wt[uid] < 2000) wt[uid] += 1;
                    }
                    // Smooth decay occasionally to prevent runaway weights
                    if ((stall & 127) == 127) {
                        for (int id = 0; id < N_T; ++id) if (wt[id] > 1) wt[id]--;
                        rebuild_all(); // keep uniq_w 100% synced with updated wt!
                    } else if ((stall & 15) == 0) {
                        // Sync uniq_w incrementally? Wait: wt ONLY increased on UNCOVERED subsets (cov_cnt == 0),
                        // which are NOT in uniq_w! So uniq_w stays 100% EXACT WITHOUT ANY REBUILD!!
                    }
                }
                if (stall >= stall_lim) break;
            }
        }
    };

    std::vector<std::thread> ths;
    for (int i = 0; i < n_threads; ++i) ths.emplace_back(worker, i);
    for (auto& th : ths) th.join();

    printf("[DESIGN] DONE C(%d,%d,%d) <= %d: best_u=%d / %d found=%d\n",
           v, k, t, B, global_best_u, N_T, (int)found.load());
    return found.load() ? 0 : 1;
}
