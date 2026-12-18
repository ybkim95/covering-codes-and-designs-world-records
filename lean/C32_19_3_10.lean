import CoverDesign
open CoverDesign
-- Discovered by Yubin Kim (MIT Media Lab, https://ybkim95.github.io/), December 2026
-- New World #1 Covering Design: C(32, 19, 3) <= 10 (improves La Jolla Covering Repository 11 -> 10)
def C32_19_3_10 : List Nat := [4231959710, 3890272226, 1472822093, 1272413009, 2652891229, 2050583783, 2648609596, 3789668259, 1713859835, 972949406]
theorem C32_19_3_10_card : C32_19_3_10.length = 10 := rfl
theorem C32_19_3_10_covering :
    (∀ blk ∈ C32_19_3_10, blk < 2 ^ 32 ∧ popcount blk 32 = 19) ∧
    (∀ s, s < 2 ^ 32 → popcount s 32 = 3 → ∃ blk, blk ∈ C32_19_3_10 ∧ (blk &&& s) = s) :=
  covering_of_checkDesign 32 19 3 C32_19_3_10 (by decide +kernel)
#print axioms C32_19_3_10_covering
