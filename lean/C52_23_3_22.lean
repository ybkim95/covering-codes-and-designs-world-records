import CoverDesign
open CoverDesign
-- Discovered by Yubin Kim (MIT Media Lab, https://ybkim95.github.io/), December 2026
-- New World #1 Covering Design: C(52, 23, 3) <= 22 (improves La Jolla Covering Repository 23 -> 22)
def C52_23_3_22 : List Nat := [4038964329863554, 519432834328601, 1049356213587525, 218929290821993, 2841297428011034, 3589411362123931, 2320177876991590, 1191462675484636, 2574326375323454, 135165645459012, 3827272305236099, 1865078183061133, 810378343851805, 852764121776488, 665183823439920, 3769235933402790, 4294753506767058, 1273589929984241, 4121589338642087, 1580222895008169, 388712379180948, 2396674512695627]
theorem C52_23_3_22_card : C52_23_3_22.length = 22 := rfl
theorem C52_23_3_22_covering :
    (∀ blk ∈ C52_23_3_22, blk < 2 ^ 52 ∧ popcount blk 52 = 23) ∧
    (∀ s, s < 2 ^ 52 → popcount s 52 = 3 → ∃ blk, blk ∈ C52_23_3_22 ∧ (blk &&& s) = s) :=
  covering_of_checkDesign 52 23 3 C52_23_3_22 (by decide +kernel)
#print axioms C52_23_3_22_covering
