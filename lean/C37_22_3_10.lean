import CoverDesign
open CoverDesign
-- Discovered by Yubin Kim (MIT Media Lab, https://ybkim95.github.io/), December 2026
-- New World #1 Covering Design: C(37, 22, 3) <= 10 (improves La Jolla Covering Repository 11 -> 10)
def C37_22_3_10 : List Nat := [88514338636, 65676226501, 111524607395, 119509234397, 128208582809, 66105304507, 40478665447, 80529938490, 97532827510, 17963798398]
theorem C37_22_3_10_card : C37_22_3_10.length = 10 := rfl
theorem C37_22_3_10_covering :
    (∀ blk ∈ C37_22_3_10, blk < 2 ^ 37 ∧ popcount blk 37 = 22) ∧
    (∀ s, s < 2 ^ 37 → popcount s 37 = 3 → ∃ blk, blk ∈ C37_22_3_10 ∧ (blk &&& s) = s) :=
  covering_of_checkDesign 37 22 3 C37_22_3_10 (by decide +kernel)
#print axioms C37_22_3_10_covering
