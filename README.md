# World-Record Binary Covering Codes $K(n, R)$ & Covering Designs $C(v, k, t)$ — Formally Proved in the Lean 4 Kernel

**Author:** [Yubin Kim](https://ybkim95.github.io/) (MIT Media Lab)  
**Date:** December 18, 2026  
**Formal Verification:** Lean `4.37.1` (`by decide +kernel`, **zero `sorry`**, **zero `native_decide`**, axioms strictly `[propext, Classical.choice, Quot.sound]`)  
**Preprint Source:** [`paper/main.tex`](paper/main.tex) (*"New World-Record Binary Covering Codes and Covering Designs Verified in the Lean 4 Kernel"*)

---

## Highlights

This repository publishes **15 new independent World #1 upper bounds (+ 1 formally proved infinite Amalgamated Direct Sum family)** across two classical open extremal combinatorics tables:

1. **5 New World #1 Binary Covering Codes $K(n, R)$ (+ 1 Infinite ADS Family)** beating both **Kéri's canonical tables** and **Quantavane's December 12, 2026 Lean 4 benchmarks**:
   - **$K(20, 6) \le 48$** — beats Quantavane (`54`) by **$-6$ ($-11.1\%$)** and Kéri (`64`) by **$-16$ ($-25.0\%$)**, plus a **Lean 4 kernel-proved infinite family $\forall t \in \mathbb{N},\; K(20 + 2t, 6 + t) \le 48$** via formalized Amalgamated Direct Sum (`ADSCov.lean`)!
   - **$K(28, 6) \le 3{,}072$** ($3 \times [28, 10]$) — beats Quantavane (`3,328`) by **$-256$ ($-7.7\%$)** and Kéri (`3,584`) by **$-512$ ($-14.3\%$)**!
   - **$K(26, 7) \le 256$** (pure linear $[26, 8]$) — beats Kéri (`384`) by **$-128$ ($-33.3\%$)**!
   - **$K(31, 8) \le 1{,}024$** (pure linear $[31, 10]$) — beats Kéri (`1,344`) by **$-320$ ($-23.8\%$)**!
   - **$K(22, 5) \le 480$** ($15 \times [22, 5]$) — beats Kéri (`512`) by **$-32$ ($-6.25\%$)**!

2. **10 New World #1 Covering Designs $C(v, k, t)$ across $t \in \{2, 3, 4\}$** beating the official **La Jolla Covering Repository (LJCR)** (Zenodo `doi:10.5281/zenodo.19735294`) and audited non-dominated under both point-deletion and point-addition monotonicity against all 9,482 LJCR entries and all published Quantavane covering designs — **every single one formally proved inside the Lean 4.37.1 kernel**!

---

## 1. Binary Covering Codes $K(n, R)$ — Master Record Table

| Parameter | New Bound | Structure | Kéri (2011) | Quantavane (Dec 2026) | Improvement | Lean 4 Kernel Proof | Axioms | Certificate |
|---|---:|---|---:|---:|---|---|---|---|
| **$K(20, 6)$** | **$\le 48$** | Explicit (ADS-normal) | 64 | 54 | **$-6$ ($-11.1\%$)** / $-16$ | [`lean/K20_6_48.lean`](lean/K20_6_48.lean) | `[propext, Classical.choice, Quot.sound]` | [`codes/K20_6_48.txt`](codes/K20_6_48.txt) |
| **$K(20+2t, 6+t)$** | **$\le 48$ ($\forall t \ge 0$)** | ADS $\oplus \mathrm{Rep}(3)^t$ | $\le 64$ | $\le 54$ | **Infinite family** | [`lean/K20_6_48_ads.lean`](lean/K20_6_48_ads.lean) | `[propext, Classical.choice, Quot.sound]` | [`codes/K20_6_48.txt`](codes/K20_6_48.txt) |
| **$K(28, 6)$** | **$\le 3{,}072$** | $3 \times [28, 10]$ ($r=18$) | 3,584 | 3,328 | **$-256$ ($-7.7\%$)** / $-512$ | [`lean/K28_6_3072.lean`](lean/K28_6_3072.lean) | `[propext, Classical.choice, Quot.sound]` | [`codes/K28_6_3072.txt`](codes/K28_6_3072.txt) |
| **$K(26, 7)$** | **$\le 256$** | Linear $[26, 8]$ ($r=18$) | 384 | — | **$-128$ ($-33.3\%$)** | [`lean/K26_7_256_syn.lean`](lean/K26_7_256_syn.lean) | `[propext, Classical.choice, Quot.sound]` | [`codes/K26_7_256.txt`](codes/K26_7_256.txt) |
| **$K(31, 8)$** | **$\le 1{,}024$** | Linear $[31, 10]$ ($r=21$) | 1,344 | — | **$-320$ ($-23.8\%$)** | [`lean/K31_8_1024_syn.lean`](lean/K31_8_1024_syn.lean) | `[propext, Classical.choice, Quot.sound]` | [`codes/K31_8_1024.txt`](codes/K31_8_1024.txt) |
| **$K(22, 5)$** | **$\le 480$** | $15 \times [22, 5]$ ($r=17$) | 512 | — | **$-32$ ($-6.25\%$)** | [`lean/K22_5_480.lean`](lean/K22_5_480.lean) | `[propext, Classical.choice, Quot.sound]` | [`codes/K22_5_480.txt`](codes/K22_5_480.txt) |

---

## 2. Covering Designs $C(v, k, t)$ — Master Record Table

| Parameter | New Bound | LJCR Prev. | Improvement | Monotonicity Dominated? | Lean 4 Kernel Proof | Axioms | Certificate |
|---|---:|---:|---:|---|---|---|---|
| **$C(95, 21, 2)$** | **$\le 27$** | 28 | $-1$ | 0 (None) | [`lean/C95_21_2_27.lean`](lean/C95_21_2_27.lean) | `[propext, Classical.choice, Quot.sound]` | [`designs/C_95_21_2_27.txt`](designs/C_95_21_2_27.txt) |
| **$C(30, 12, 3)$** | **$\le 29$** | 30 | $-1$ | 0 (None) | [`lean/C30_12_3_29.lean`](lean/C30_12_3_29.lean) | `[propext, Classical.choice, Quot.sound]` | [`designs/C_30_12_3_29.txt`](designs/C_30_12_3_29.txt) |
| **$C(32, 19, 3)$** | **$\le 10$** | 11 | $-1$ | 0 (None) | [`lean/C32_19_3_10.lean`](lean/C32_19_3_10.lean) | `[propext, Classical.choice, Quot.sound]` | [`designs/C_32_19_3_10.txt`](designs/C_32_19_3_10.txt) |
| **$C(37, 22, 3)$** | **$\le 10$** | 11 | $-1$ | 0 (None) | [`lean/C37_22_3_10.lean`](lean/C37_22_3_10.lean) | `[propext, Classical.choice, Quot.sound]` | [`designs/C_37_22_3_10.txt`](designs/C_37_22_3_10.txt) |
| **$C(43, 18, 3)$** | **$\le 26$** | 27 | $-1$ | 0 (None) | [`lean/C43_18_3_26.lean`](lean/C43_18_3_26.lean) | `[propext, Classical.choice, Quot.sound]` | [`designs/C_43_18_3_26.txt`](designs/C_43_18_3_26.txt) |
| **$C(47, 18, 3)$** | **$\le 33$** | 34 | $-1$ | 0 (None) | [`lean/C47_18_3_33.lean`](lean/C47_18_3_33.lean) | `[propext, Classical.choice, Quot.sound]` | [`designs/C_47_18_3_33.txt`](designs/C_47_18_3_33.txt) |
| **$C(52, 23, 3)$** | **$\le 22$** | 23 | $-1$ | 0 (None) | [`lean/C52_23_3_22.lean`](lean/C52_23_3_22.lean) | `[propext, Classical.choice, Quot.sound]` | [`designs/C_52_23_3_22.txt`](designs/C_52_23_3_22.txt) |
| **$C(53, 20, 3)$** | **$\le 34$** | 35 | $-1$ | 0 (None) | [`lean/C53_20_3_34.lean`](lean/C53_20_3_34.lean) | `[propext, Classical.choice, Quot.sound]` | [`designs/C_53_20_3_34.txt`](designs/C_53_20_3_34.txt) |
| **$C(61, 25, 3)$** | **$\le 27$** | 28 | $-1$ | 0 (None) | [`lean/C61_25_3_27.lean`](lean/C61_25_3_27.lean) | `[propext, Classical.choice, Quot.sound]` | [`designs/C_61_25_3_27.txt`](designs/C_61_25_3_27.txt) |
| **$C(34, 20, 4)$** | **$\le 22$** | 23 | $-1$ | 0 (None) | [`lean/C34_20_4_22.lean`](lean/C34_20_4_22.lean) | `[propext, Classical.choice, Quot.sound]` | [`designs/C_34_20_4_22.txt`](designs/C_34_20_4_22.txt) |

---

## 3. One-Command Independent Verification

### A. Formal Lean 4 Kernel Re-Verification (Zero Mathlib, Zero `native_decide`, Zero `sorry`)
```bash
bash lean/verify_all_lean.sh
```
Compiles our four self-contained Lean 4 soundness modules (`CovCode.lean`, `SyndromeCov.lean`, `ADSCov.lean`, `CoverDesign.lean`) and kernel-verifies all 16 record theorems from scratch.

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
  title        = {New World-Record Binary Covering Codes and Covering Designs Verified in the Lean 4 Kernel},
  year         = {2026},
  month        = dec,
  institution  = {MIT Media Lab},
  howpublished = {\url{https://github.com/ybkim95/covering-codes-and-designs-world-records}}
}
```
