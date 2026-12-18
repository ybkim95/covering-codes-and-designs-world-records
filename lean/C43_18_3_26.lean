import CoverDesign
open CoverDesign
-- Discovered by Yubin Kim (MIT Media Lab, https://ybkim95.github.io/), December 2026
-- New World #1 Covering Design: C(43, 18, 3) <= 26 (improves La Jolla Covering Repository 27 -> 26)
def C43_18_3_26 : List Nat := [5536666120975, 6642541923028, 2761211452776, 1672492967059, 599626450348, 5482301457924, 1591488998435, 608154093852, 2720731005260, 4432130611744, 498383753624, 5300092749611, 2603223105767, 3900125049927, 5679943299748, 6620193768283, 175830124727, 7628053354064, 1812549444920, 3646035470792, 6414570565248, 2909857373379, 358192009267, 1479916796948, 4537810602891, 7847153279600]
theorem C43_18_3_26_card : C43_18_3_26.length = 26 := rfl
theorem C43_18_3_26_covering :
    (∀ blk ∈ C43_18_3_26, blk < 2 ^ 43 ∧ popcount blk 43 = 18) ∧
    (∀ s, s < 2 ^ 43 → popcount s 43 = 3 → ∃ blk, blk ∈ C43_18_3_26 ∧ (blk &&& s) = s) :=
  covering_of_checkDesign 43 18 3 C43_18_3_26 (by decide +kernel)
#print axioms C43_18_3_26_covering
