import CoverDesign
open CoverDesign
-- Discovered by Yubin Kim (MIT Media Lab, https://ybkim95.github.io/), December 2026
-- New World #1 Covering Design: C(34, 20, 4) <= 22 (improves La Jolla Covering Repository 23 -> 22)
def C34_20_4_22 : List Nat := [13664982456, 2523622331, 6281078239, 16539892324, 13534039039, 15835680664, 11924129179, 15595920999, 9930768892, 1327865787, 15754777711, 2044489319, 3329612764, 523972572, 8576426424, 14873967512, 17062410752, 16523132419, 11117360636, 9126097307, 16932861031, 7200526807]
theorem C34_20_4_22_card : C34_20_4_22.length = 22 := rfl
theorem C34_20_4_22_covering :
    (∀ blk ∈ C34_20_4_22, blk < 2 ^ 34 ∧ popcount blk 34 = 20) ∧
    (∀ s, s < 2 ^ 34 → popcount s 34 = 4 → ∃ blk, blk ∈ C34_20_4_22 ∧ (blk &&& s) = s) :=
  covering_of_checkDesign 34 20 4 C34_20_4_22 (by decide +kernel)
#print axioms C34_20_4_22_covering
