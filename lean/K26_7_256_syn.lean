import SyndromeCov
open SyndromeCov CovCode
-- Discovered by Yubin Kim (MIT Media Lab, https://ybkim95.github.io/), December 2026
-- New World #1 Upper Bound: K(26, 7) <= 256 (pure linear [26, 8] code; improves Keri 384 by -128 words, -33.3%)
-- Source: WORLD1_K26_7_256.txt | sha256: e0afca39d87f35cf79e8d38d94b76e179f3231214957e7ab77492184fb822b6d
def K26_7_A : List Nat := [40675, 131089, 211064, 239078, 117167, 191508, 149338, 80789]
def K26_7_L : List Nat := [0]

theorem K26_7_256_params :
    K26_7_A.length = 8 ∧ K26_7_L.length = 1 ∧ K26_7_L.Nodup ∧
    K26_7_A.all (· < 2 ^ 18) = true ∧ K26_7_L.all (· < 2 ^ 18) = true := by decide +kernel

theorem K26_7_256_covering :
    ∀ y, y < 2 ^ 26 → ∃ l u, l ∈ K26_7_L ∧ u < 2 ^ 8 ∧ dst y (encode 18 K26_7_A l u) 26 ≤ 7 :=
  cover_of_synCheck 18 7 K26_7_A K26_7_L
    (by intro a ha; exact of_decide_eq_true (List.all_eq_true.mp K26_7_256_params.2.2.2.1 a ha))
    (by intro l hl; exact of_decide_eq_true (List.all_eq_true.mp K26_7_256_params.2.2.2.2 l hl))
    (by decide +kernel)

#print axioms K26_7_256_covering
#print axioms K26_7_256_params
