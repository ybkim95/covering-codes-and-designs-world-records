import CoverDesign
open CoverDesign
-- Discovered by Yubin Kim (MIT Media Lab, https://ybkim95.github.io/), December 2026
-- New World #1 Covering Design: C(30, 12, 3) <= 29 (improves La Jolla Covering Repository 30 -> 29)
def C30_12_3_29 : List Nat := [956637868, 942970192, 674296168, 550738956, 655921795, 692214480, 265290563, 289748580, 977677345, 1015829570, 135990732, 389351450, 597694345, 747122810, 708923605, 70348323, 294633737, 340043178, 284975280, 42706736, 191399497, 610998534, 302397673, 71624090, 339083807, 212043974, 25734453, 120742950, 311216908]
theorem C30_12_3_29_card : C30_12_3_29.length = 29 := rfl
theorem C30_12_3_29_covering :
    (∀ blk ∈ C30_12_3_29, blk < 2 ^ 30 ∧ popcount blk 30 = 12) ∧
    (∀ s, s < 2 ^ 30 → popcount s 30 = 3 → ∃ blk, blk ∈ C30_12_3_29 ∧ (blk &&& s) = s) :=
  covering_of_checkDesign 30 12 3 C30_12_3_29 (by decide +kernel)
#print axioms C30_12_3_29_covering
