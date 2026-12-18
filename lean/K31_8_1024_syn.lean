import SyndromeCov
open SyndromeCov CovCode
-- Discovered by Yubin Kim (MIT Media Lab, https://ybkim95.github.io/), December 2026
-- New World #1 Upper Bound: K(31, 8) <= 1024 (pure linear [31, 10] code; improves Keri 1344 by -320 words, -23.8%)
-- Source: WORLD1_K31_8_1024.txt | sha256: 2487cbdc025dc508301076b74b545a1e607b79388407022186e54b582259aa55
def K31_8_A : List Nat := [1885337, 1567536, 990830, 586345, 1661826, 683735, 801204, 737334, 1123545, 247862]
def K31_8_L : List Nat := [0]

theorem K31_8_1024_params :
    K31_8_A.length = 10 ∧ K31_8_L.length = 1 ∧ K31_8_L.Nodup ∧
    K31_8_A.all (· < 2 ^ 21) = true ∧ K31_8_L.all (· < 2 ^ 21) = true := by decide +kernel

theorem K31_8_1024_covering :
    ∀ y, y < 2 ^ 31 → ∃ l u, l ∈ K31_8_L ∧ u < 2 ^ 10 ∧ dst y (encode 21 K31_8_A l u) 31 ≤ 8 :=
  cover_of_synCheck 21 8 K31_8_A K31_8_L
    (by intro a ha; exact of_decide_eq_true (List.all_eq_true.mp K31_8_1024_params.2.2.2.1 a ha))
    (by intro l hl; exact of_decide_eq_true (List.all_eq_true.mp K31_8_1024_params.2.2.2.2 l hl))
    (by decide +kernel)

#print axioms K31_8_1024_covering
#print axioms K31_8_1024_params
