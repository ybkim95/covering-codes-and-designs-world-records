import CovCode
open CovCode
-- Discovered by Yubin Kim (MIT Media Lab, https://ybkim95.github.io/), December 2026
-- New World #1 Upper Bound: K(20, 6) <= 48 (improves Quantavane Dec 12 2026 K(20,6)<=54 & Keri 64)
-- Source file: WORLD1_K20_6_48.txt | sha256: 4f4532c81a0accff48314b81fdc3b0afdc67a35d2c8dc3d53938e084a6071424 | 48 distinct sorted codewords in F_2^20
def K20_6_48 : List Nat := [
  0, 43103, 72562, 91814, 114477, 123864, 154505, 159027, 165308, 168679, 220382, 259137, 280399, 291317, 318996, 325802,
  330985, 365971, 407160, 438210, 469653, 471310, 508475, 510308, 538267, 540100, 577265, 578922, 610365, 641415, 682604, 717590,
  722773, 729579, 757258, 768176, 789438, 828193, 879896, 883267, 889548, 894070, 924711, 934098, 956761, 976013, 1005472, 1048575]

theorem K20_6_48_card : K20_6_48.length = 48 ∧ K20_6_48.Nodup ∧ K20_6_48.all (· < 2 ^ 20) = true := by decide +kernel

theorem K20_6_48_covering : ∀ y, y < 2 ^ 20 → ∃ c, c ∈ K20_6_48 ∧ dst y c 20 ≤ 6 :=
  cover_of_check 20 6 K20_6_48 (by decide +kernel)

#print axioms K20_6_48_covering
#print axioms K20_6_48_card
