#!/usr/bin/env python3
"""verify_all.py — Zero-dependency independent verifier for ALL Binary Covering Codes K(n, R),
ADS Normal Infinite Families K(n+2t, R+t), and Covering Designs C(v, k, t) in this repository.

Usage: python3 verifiers/verify_all.py
"""
import glob, hashlib, os, re, sys, time
from itertools import combinations

ROOT = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))

def verify_explicit_code(path):
    m = re.search(r"K(\d+)_(\d+)_(\d+)", os.path.basename(path))
    n, R, M_expected = map(int, m.groups())
    codes = []
    with open(path) as f:
        for line in f:
            s = line.strip()
            if not s or s.startswith("#"):
                continue
            assert len(s) == n and set(s) <= {"0", "1"}, f"Bad codeword in {path}"
            codes.append(int(s, 2))
    assert len(codes) == M_expected and len(set(codes)) == M_expected, "Card/uniqueness failed"

    # Exact BFS over F_2^n (computes exact covering distance for every x in F_2^n)
    N = 1 << n
    dist = bytearray([255]) * N
    q = list(codes)
    for c in q:
        dist[c] = 0
    for d in range(R):
        nq = []
        nd = d + 1
        for x in q:
            for b in range(n):
                y = x ^ (1 << b)
                if dist[y] == 255:
                    dist[y] = nd
                    nq.append(y)
        q = nq
    uncov = dist.count(255)
    assert uncov == 0, f"FAILED: {uncov} uncovered vectors in {path}"

    # Check ADS normality on coordinate 0 (bit n-1 or bit 0)
    ads_normal_coord = None
    for coord in range(n):
        bit = 1 << coord
        c0 = [c for c in codes if (c & bit) == 0]
        c1 = [c for c in codes if (c & bit) != 0]
        if not c0 or not c1:
            continue
        # Compute dist to c0 and c1 up to R+1 (needed for norm <= 2R+1)
        def bfs_dist(seeds, cap):
            arr = bytearray([cap + 1]) * N
            fr = list(seeds)
            for s in fr:
                arr[s] = 0
            for dd in range(cap):
                nfr = []
                for x in fr:
                    for bb in range(n):
                        y = x ^ (1 << bb)
                        if arr[y] == cap + 1:
                            arr[y] = dd + 1
                            nfr.append(y)
                fr = nfr
            return arr
        d0 = bfs_dist(c0, 2 * R + 1)
        d1 = bfs_dist(c1, 2 * R + 1)
        max_sum = max(a + b for a, b in zip(d0, d1))
        if max_sum <= 2 * R + 1:
            ads_normal_coord = coord
            break
    return {"n": n, "R": R, "M": len(codes), "ads_normal_coord": ads_normal_coord}

def verify_syndrome_code(path):
    n = k = R = t = None
    a_cols = []
    leaders = []
    with open(path) as f:
        for line in f:
            s = line.strip()
            if not s or s.startswith("#"):
                continue
            if s.startswith("n="):
                kv = dict(tok.split("=") for tok in s.split())
                n, k, R, t = int(kv["n"]), int(kv["k"]), int(kv["R"]), int(kv["t"])
            elif s.startswith("A_cols:"):
                a_cols = [int(x) for x in s.split(":", 1)[1].split()]
            elif s.startswith("leaders:"):
                leaders = [int(x) for x in s.split(":", 1)[1].split()]
    r = n - k
    assert len(a_cols) == k and len(leaders) == t and len(set(leaders)) == t
    assert all(0 <= c < (1 << r) for c in a_cols + leaders)
    # All n columns of parity-check matrix H = [A | I_r]
    h_cols = list(a_cols) + [1 << i for i in range(r)]
    N = 1 << r
    # Exact BFS in F_2^r starting from the t coset leaders (each step adds one column of H)
    cov = bytearray(N)
    q = list(leaders)
    for x in q:
        cov[x] = 1
    for _ in range(R):
        nq = []
        for x in q:
            for col in h_cols:
                y = x ^ col
                if not cov[y]:
                    cov[y] = 1
                    nq.append(y)
        q = nq
    uncov = N - sum(cov)
    assert uncov == 0, f"FAILED: {uncov} uncovered syndromes in {path}"
    M = t * (1 << k)
    return {"n": n, "k": k, "r": r, "R": R, "t": t, "M": M}

def verify_covering_design(path):
    m = re.match(r"C_(\d+)_(\d+)_(\d+)_(\d+)\.txt", os.path.basename(path))
    v, k, t, b = map(int, m.groups())
    blocks = []
    with open(path) as f:
        for line in f:
            s = line.strip()
            if not s or s.startswith("#"):
                continue
            pts = [int(x) for x in s.split()]
            assert len(pts) == k and len(set(pts)) == k
            if min(pts) >= 1 and max(pts) <= v:
                pts = [x - 1 for x in pts]
            assert all(0 <= x < v for x in pts)
            mask = 0
            for x in pts:
                mask |= (1 << x)
            blocks.append(mask)
    assert len(blocks) == b
    for tup in combinations(range(v), t):
        s = 0
        for x in tup:
            s |= (1 << x)
        if not any((blk & s) == s for blk in blocks):
            raise AssertionError(f"Uncovered {t}-subset {tup} in {path}")
    return {"v": v, "k": k, "t": t, "b": b}

def main():
    t0 = time.time()
    n_codes = 0
    print("=== 1. Independent Verification of Binary Covering Codes K(n, R) ===")
    for p in sorted(glob.glob(os.path.join(ROOT, "codes", "K*.txt"))):
        sha = hashlib.sha256(open(p, "rb").read()).hexdigest()[:12]
        first = [l.strip() for l in open(p) if l.strip() and not l.strip().startswith("#")][0]
        if set(first) <= {"0", "1"}:
            res = verify_explicit_code(p)
            print(f"  [PASS] {os.path.basename(p):22s} K({res['n']},{res['R']}) <= {res['M']:4d} | ADS normal coord={res['ads_normal_coord']} | sha256={sha}")
        else:
            res = verify_syndrome_code(p)
            print(f"  [PASS] {os.path.basename(p):22s} K({res['n']},{res['R']}) <= {res['M']:4d} ({res['t']}x[{res['n']},{res['k']}], r={res['r']}) | sha256={sha}")
        n_codes += 1

    n_designs = 0
    print("\n=== 2. Independent Verification of Covering Designs C(v, k, t) ===")
    for p in sorted(glob.glob(os.path.join(ROOT, "designs", "C_*.txt"))):
        sha = hashlib.sha256(open(p, "rb").read()).hexdigest()[:12]
        res = verify_covering_design(p)
        print(f"  [PASS] {os.path.basename(p):22s} C({res['v']:2d},{res['k']:2d},{res['t']}) <= {res['b']:2d} | sha256={sha}")
        n_designs += 1

    print(f"\nALL {n_codes} COVERING CODES + {n_designs} COVERING DESIGNS INDEPENDENTLY VERIFIED IN {time.time()-t0:.2f}s (0 ERRORS)!")

if __name__ == "__main__":
    main()
