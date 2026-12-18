import SyndromeCov
open SyndromeCov CovCode
-- Discovered by Yubin Kim (MIT Media Lab, https://ybkim95.github.io/), December 2026
-- New World #1 Upper Bound: K(28, 6) <= 3072 (3 coset(s) of [28, 10] linear code, r=18)
-- 
-- Source: K28_6_3072.txt | sha256: 69b5eb3a6e411ef8ce83979a1da97379af74f3cc4cd9f6474416a20439ab170f
def K28_6_3072_A : List Nat := [24311, 36060, 126623, 33639, 80507, 221481, 230700, 140953, 189891, 171530]
def K28_6_3072_L : List Nat := [0, 128860, 172587]

theorem K28_6_3072_params :
    K28_6_3072_A.length = 10 ∧ K28_6_3072_L.length = 3 ∧ K28_6_3072_L.Nodup ∧
    K28_6_3072_A.all (· < 2 ^ 18) = true ∧ K28_6_3072_L.all (· < 2 ^ 18) = true := by decide +kernel

theorem K28_6_3072_covering :
    ∀ y, y < 2 ^ 28 → ∃ l u, l ∈ K28_6_3072_L ∧ u < 2 ^ 10 ∧ dst y (encode 18 K28_6_3072_A l u) 28 ≤ 6 :=
  cover_of_synCheck 18 6 K28_6_3072_A K28_6_3072_L
    (by intro a ha; exact of_decide_eq_true (List.all_eq_true.mp K28_6_3072_params.2.2.2.1 a ha))
    (by intro l hl; exact of_decide_eq_true (List.all_eq_true.mp K28_6_3072_params.2.2.2.2 l hl))
    (by decide +kernel)

#print axioms K28_6_3072_covering
#print axioms K28_6_3072_params
