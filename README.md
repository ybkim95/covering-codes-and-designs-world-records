# Five New World-Record Binary Covering Codes $K(n, R)$ — Formally Proved in the Lean 4 Kernel

**Author:** [Yubin Kim](https://ybkim95.github.io/) (MIT)  
**Date:** December 19, 2026  
**Formal Verification:** Lean `4.37.1` (`by decide +kernel`, **zero `sorry`**, **zero `native_decide`**, axioms strictly `[propext, Classical.choice, Quot.sound]`)  
**Preprint Source:** [`paper/main.tex`](paper/main.tex) (*"Five New World-Record Binary Covering Codes Formally Verified in the Lean 4 Kernel"*)

---

## Highlights

### 1. Five Undisputed New World #1 Binary Covering Codes $K(n, R)$ (+ 1 Infinite ADS Family)

All five bounds below strictly improve upon **both** Gerzson Kéri's canonical tables (2011) **and** Quantavane's December 12, 2026 Lean 4 benchmarks (verified live as of December 19, 2026):

| Parameter | New Bound | Structure | Kéri (2011) | Quantavane (Dec 2026) | Improvement vs. Live SOTA | Lean 4 Kernel Proof | Axioms | Certificate |
|---|---:|---|---:|---:|---|---|---|---|
| **$K(20, 6)$** | **$\le 48$** | Explicit (ADS-normal) | 64 | 54 | **$-6$ ($-11.1\%$)** / $-16$ vs Kéri | [`lean/K20_6_48.lean`](lean/K20_6_48.lean) | `[propext, Classical.choice, Quot.sound]` | [`codes/K20_6_48.txt`](codes/K20_6_48.txt) |
| **$K(20+2t, 6+t)$** | **$\le 48$ ($\forall t \ge 0$)** | ADS $\oplus \mathrm{Rep}(3)^t$ | $\le 64$ | $\le 54$ ($t{=}0$), $48$ ($t{=}1..4$) | **Infinite formally proved family** | [`lean/K20_6_48_ads.lean`](lean/K20_6_48_ads.lean) | `[propext, Classical.choice, Quot.sound]` | [`codes/K20_6_48.txt`](codes/K20_6_48.txt) |
| **$K(28, 6)$** | **$\le 3{,}072$** | $3 \times [28, 10]$ ($r=18$) | 3,584 | 3,328 | **$-256$ ($-7.7\%$)** / $-512$ vs Kéri | [`lean/K28_6_3072.lean`](lean/K28_6_3072.lean) | `[propext, Classical.choice, Quot.sound]` | [`codes/K28_6_3072.txt`](codes/K28_6_3072.txt) |
| **$K(26, 7)$** | **$\le 256$** | Linear $[26, 8]$ ($r=18$) | 384 | — | **$-128$ ($-33.3\%$)** | [`lean/K26_7_256_syn.lean`](lean/K26_7_256_syn.lean) | `[propext, Classical.choice, Quot.sound]` | [`codes/K26_7_256.txt`](codes/K26_7_256.txt) |
| **$K(31, 8)$** | **$\le 1{,}024$** | Linear $[31, 10]$ ($r=21$) | 1,344 | — | **$-320$ ($-23.8\%$)** | [`lean/K31_8_1024_syn.lean`](lean/K31_8_1024_syn.lean) | `[propext, Classical.choice, Quot.sound]` | [`codes/K31_8_1024.txt`](codes/K31_8_1024.txt) |
| **$K(22, 5)$** | **$\le 480$** | $15 \times [22, 5]$ ($r=17$) | 512 | — | **$-32$ ($-6.25\%$)** | [`lean/K22_5_480.lean`](lean/K22_5_480.lean) | `[propext, Classical.choice, Quot.sound]` | [`codes/K22_5_480.txt`](codes/K22_5_480.txt) |

Notably:
- Our ADS-normal code **$K(20, 6) \le 48$** settles the base of the diagonal $K(20+2t, 6+t) \le 48$ ($\forall t \ge 0$), simultaneously beating Quantavane's $K(20, 6) \le 54$ and formally unifying their separate $48$-codeword bounds at $(22, 7), (24, 8), (26, 9), (28, 10)$ inside a single Lean 4 kernel theorem (`ADSCov.lean`).
- Our pure linear $[26, 8]$ code **$K(26, 7) \le 256$** resolves the base of the diagonal $(26+2t, 7+t) \le 256$ previously reported only from $(28, 8)$ upward.

---

### 2. Companion Artifacts: 10 Pure-Kernel Lean 4 Formalizations of Covering Designs $C(v, k, t)$

Alongside the five new binary covering code world records above, this repository also includes **10 independent covering design constructions** (`designs/C_*.txt`, formally verified in the Lean 4.37.1 kernel via `CoverDesign.lean`) that strictly improve upon **Dan Gordon's final frozen March 2026 La Jolla Covering Repository snapshot** (Zenodo `doi:10.5281/zenodo.19735294`) and were audited live against **`coveringrepository.com`** on December 19, 2026:

> **Priority & Attribution Audit (December 19, 2026):** Live verification on `coveringrepository.com` confirmed that all 10 of these covering design bounds were previously reached in September–November 2026 by contributors on `coveringrepository.com` (credited below). We therefore do **not** claim world-record priority for these 10 covering designs; we release them transparently as **independent constructive certificates with pure-kernel Lean 4.37.1 formal proofs**.

| Parameter | Bound | Frozen LJCR (Mar 2026) | Live `coveringrepository.com` (Prior Holder & Date) | Lean 4 Kernel Proof | Certificate |
|---|---:|---:|---|---|---|
| $C(95, 21, 2)$ | $\le 27$ | 28 | 27 (Peter S., 30 Sep 2026) | [`lean/C95_21_2_27.lean`](lean/C95_21_2_27.lean) | [`designs/C_95_21_2_27.txt`](designs/C_95_21_2_27.txt) |
| $C(30, 12, 3)$ | $\le 29$ | 30 | 29 (Hossein F, 20 Oct 2026) | [`lean/C30_12_3_29.lean`](lean/C30_12_3_29.lean) | [`designs/C_30_12_3_29.txt`](designs/C_30_12_3_29.txt) |
| $C(32, 19, 3)$ | $\le 10$ | 11 | 10 (Wynand van Staden, 18 Oct 2026) | [`lean/C32_19_3_10.lean`](lean/C32_19_3_10.lean) | [`designs/C_32_19_3_10.txt`](designs/C_32_19_3_10.txt) |
| $C(37, 22, 3)$ | $\le 10$ | 11 | 10 (Peter S., 30 Sep 2026) | [`lean/C37_22_3_10.lean`](lean/C37_22_3_10.lean) | [`designs/C_37_22_3_10.txt`](designs/C_37_22_3_10.txt) |
| $C(43, 18, 3)$ | $\le 26$ | 27 | 26 (Wynand van Staden, 18 Oct 2026) | [`lean/C43_18_3_26.lean`](lean/C43_18_3_26.lean) | [`designs/C_43_18_3_26.txt`](designs/C_43_18_3_26.txt) |
| $C(47, 18, 3)$ | $\le 33$ | 34 | 33 (Tianyi Z., 23 Nov 2026) | [`lean/C47_18_3_33.lean`](lean/C47_18_3_33.lean) | [`designs/C_47_18_3_33.txt`](designs/C_47_18_3_33.txt) |
| $C(52, 23, 3)$ | $\le 22$ | 23 | 22 (Hossein F, 22 Oct 2026) | [`lean/C52_23_3_22.lean`](lean/C52_23_3_22.lean) | [`designs/C_52_23_3_22.txt`](designs/C_52_23_3_22.txt) |
| $C(53, 20, 3)$ | $\le 34$ | 35 | 34 (Wynand van Staden, 18 Oct 2026) | [`lean/C53_20_3_34.lean`](lean/C53_20_3_34.lean) | [`designs/C_53_20_3_34.txt`](designs/C_53_20_3_34.txt) |
| $C(61, 25, 3)$ | $\le 27$ | 28 | 27 (Hossein F, 22 Oct 2026) | [`lean/C61_25_3_27.lean`](lean/C61_25_3_27.lean) | [`designs/C_61_25_3_27.txt`](designs/C_61_25_3_27.txt) |
| $C(34, 20, 4)$ | $\le 22$ | 23 | 22 (Wynand van Staden, 18 Oct 2026) | [`lean/C34_20_4_22.lean`](lean/C34_20_4_22.lean) | [`designs/C_34_20_4_22.txt`](designs/C_34_20_4_22.txt) |

---

## 3. One-Command Independent Verification

### A. Formal Lean 4 Kernel Re-Verification (Zero Mathlib, Zero `native_decide`, Zero `sorry`)
```bash
bash lean/verify_all_lean.sh
```
Compiles all four self-contained Lean 4 soundness modules (`CovCode.lean`, `SyndromeCov.lean`, `ADSCov.lean`, `CoverDesign.lean`) and kernel-verifies all 16 record theorems from scratch.

### B. Zero-Dependency Standalone Python 3 Verification
```bash
python3 verifiers/verify_all.py
```
Independently parses all plain-text certificates in `codes/` and `designs/`, verifies exact coverage via BFS / $\binom{v}{t}$ enumeration and ADS normality, and prints SHA-256 digests.

---

## 4. Citation

```bibtex
@misc{kim2026covering,
  author       = {Kim, Yubin},
  title        = {Five New World-Record Binary Covering Codes Formally Verified in the Lean 4 Kernel},
  year         = {2026},
  month        = dec,
  institution  = {MIT},
  howpublished = {\url{https://github.com/ybkim95/covering-codes-and-designs-world-records}}
}
```
