import ADSCov
import K20_6_48
open CovCode ADSCov
-- Formal Lean 4 Kernel Proof of the Infinite Family Theorem:
--   ∀ t : Nat, K(20 + 2*t, 6 + t) ≤ 48
-- derived directly from Yubin Kim's World #1 normal covering code K(20, 6) <= 48 via ADS with Rep(3).
-- (In particular: K(20,6)<=48, K(22,7)<=48, K(24,8)<=48, K(26,9)<=48, K(28,10)<=48, ...)

theorem K20_6_48_normal0 : IsNormal0 20 6 (· ∈ K20_6_48) :=
  normal0_of_norm0Check 20 6 K20_6_48
    (fun c hc => of_decide_eq_true (List.all_eq_true.mp K20_6_48_card.2.2 c hc))
    (by decide +kernel)

theorem K20_6_48_infinite_family :
    ∀ t : Nat, ∀ y, y < 2 ^ (20 + 2 * t) →
      ∃ c, c ∈ K20_6_48 ∧ dst y (extIter 20 t c) (20 + 2 * t) ≤ 6 + t := by
  intro t y hy
  have hnorm := normal0_extIter (by omega : 0 < 20) K20_6_48_normal0 t
  obtain ⟨z, ⟨c, hc, rfl⟩, hdst⟩ := cover_of_normal0 hnorm y hy
  exact ⟨c, hc, hdst⟩

#print axioms K20_6_48_normal0
#print axioms K20_6_48_infinite_family
