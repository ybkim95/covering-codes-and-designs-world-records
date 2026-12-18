import SyndromeCov
open SyndromeCov CovCode
-- Discovered by Yubin Kim (MIT Media Lab, https://ybkim95.github.io/), December 2026
-- New World #1 Upper Bound: K(22, 5) <= 480 (15 coset(s) of [22, 5] linear code, r=17)
-- 
-- Source: K22_5_480_keri.txt | sha256: bad6931cdece4a6f75cd61ec10b7213ff175e9848621d05420d61573f9d05c28
def K22_5_480_A : List Nat := [19565, 19063, 33543, 15610, 9625]
def K22_5_480_L : List Nat := [0, 1947, 10386, 12041, 37546, 38193, 47672, 48547, 79685, 86200, 87843, 115218, 116105, 125568, 126235]

theorem K22_5_480_params :
    K22_5_480_A.length = 5 ∧ K22_5_480_L.length = 15 ∧ K22_5_480_L.Nodup ∧
    K22_5_480_A.all (· < 2 ^ 17) = true ∧ K22_5_480_L.all (· < 2 ^ 17) = true := by decide +kernel

theorem K22_5_480_covering :
    ∀ y, y < 2 ^ 22 → ∃ l u, l ∈ K22_5_480_L ∧ u < 2 ^ 5 ∧ dst y (encode 17 K22_5_480_A l u) 22 ≤ 5 :=
  cover_of_synCheck 17 5 K22_5_480_A K22_5_480_L
    (by intro a ha; exact of_decide_eq_true (List.all_eq_true.mp K22_5_480_params.2.2.2.1 a ha))
    (by intro l hl; exact of_decide_eq_true (List.all_eq_true.mp K22_5_480_params.2.2.2.2 l hl))
    (by decide +kernel)

#print axioms K22_5_480_covering
#print axioms K22_5_480_params
