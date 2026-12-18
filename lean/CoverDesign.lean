/-
CoverDesign.lean — Core Lean 4 (no Mathlib, no native_decide, no sorry).
Formally verifies (v, k, t) covering designs:
Given a list of blocks (each a Nat bitmask < 2^v of exactly k set bits),
`checkDesign v k t blocks = true` formally proves:
  1) Every block has popcount = k and lies inside {0, ..., v-1}
  2) Every t-subset of {0, ..., v-1} is a subset of at least one block!
-/
namespace CoverDesign

def popcount (x : Nat) : Nat → Nat
  | 0 => 0
  | n + 1 => popcount x n + (if x.testBit n then 1 else 0)

/-- True iff all blocks are valid k-subsets of {0..v-1}. -/
def validBlocks (v k : Nat) (blocks : List Nat) : Bool :=
  blocks.all (fun b => decide (b < 2 ^ v) && decide (popcount b v == k))

/-- Check that every t-subset of {0..m-1} (accumulated as mask `sub`) is contained in some block in `blocks`. -/
def checkSubsets (blocks : List Nat) : Nat → Nat → Nat → Bool
  | 0, _, sub => blocks.any (fun b => (b &&& sub) == sub)
  | _ + 1, 0, _ => true
  | t + 1, m + 1, sub =>
    if m + 1 < t + 1 then true
    else checkSubsets blocks (t + 1) m sub && checkSubsets blocks t m (sub ||| (2 ^ m))

def checkDesign (v k t : Nat) (blocks : List Nat) : Bool :=
  validBlocks v k blocks && checkSubsets blocks t v 0

/-- Soundness of checkSubsets: if checkSubsets blocks t m sub = true, then for every
    t-element subset `s` of {0..m-1}, there exists b ∈ blocks covering `sub ||| s`. -/
theorem checkSubsets_sound (blocks : List Nat) :
    ∀ t m sub, checkSubsets blocks t m sub = true →
      ∀ s, s < 2 ^ m → popcount s m = t →
        ∃ b, b ∈ blocks ∧ (b &&& (sub ||| s)) = (sub ||| s) := by
  intro t
  induction t with
  | zero =>
    intro m sub h s hs hpop
    -- popcount s m = 0 and s < 2^m implies s = 0
    have hs0 : s = 0 := by
      apply Nat.eq_of_testBit_eq
      intro j
      rw [Nat.zero_testBit]
      by_cases hj : j < m
      · -- show s.testBit j = false from popcount s m = 0
        have aux : ∀ n, popcount s n = 0 → ∀ i, i < n → s.testBit i = false := by
          intro n
          induction n with
          | zero => intro _ i hi; omega
          | succ n ih =>
            intro hp i hi
            simp only [popcount] at hp
            have hp0 : popcount s n = 0 := by split at hp <;> omega
            have hbit : s.testBit n = false := by
              cases hb : s.testBit n
              · rfl
              · simp [hb] at hp
            by_cases hin : i = n
            · subst hin; exact hbit
            · exact ih hp0 i (by omega)
        exact aux m hpop j hj
      · exact Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le hs (Nat.pow_le_pow_right (by omega) (by omega)))
    subst hs0
    simp only [Nat.or_zero]
    simp only [checkSubsets, List.any_eq_true, beq_iff_eq] at h
    exact h
  | succ t ih =>
    intro m
    induction m with
    | zero =>
      intro sub _ s _ hpop
      simp [popcount] at hpop
    | succ m ihm =>
      intro sub h s hs hpop
      have hpop_le : ∀ n, popcount s n ≤ n := by
        intro n; induction n with
        | zero => simp [popcount]
        | succ n ihn => simp only [popcount]; split <;> omega
      have hle : t + 1 ≤ m + 1 := by have := hpop_le (m + 1); omega
      have hnotlt : ¬ (m + 1 < t + 1) := by omega
      simp only [checkSubsets, hnotlt, ↓reduceIte, Bool.and_eq_true] at h
      simp only [popcount] at hpop
      cases hb : s.testBit m
      · -- bit m of s is 0 -> s < 2^m and popcount s m = t + 1
        simp only [hb, Bool.false_eq_true, ↓reduceIte, Nat.add_zero] at hpop
        have hsm : s < 2 ^ m := by
          rcases Nat.lt_or_ge s (2 ^ m) with hl | hge
          · exact hl
          · have htb := Nat.testBit_of_two_pow_le_and_two_pow_add_one_gt hge hs
            rw [hb] at htb; exact absurd htb (by decide)
        exact ihm sub h.1 s hsm hpop
      · -- bit m of s is 1 -> s = (s - 2^m) ||| 2^m
        simp only [hb, ↓reduceIte] at hpop
        have hge : 2 ^ m ≤ s := by
          rcases Nat.lt_or_ge s (2 ^ m) with hl | hge
          · have := Nat.testBit_lt_two_pow hl; rw [hb] at this; exact absurd this (by decide)
          · exact hge
        have hsm : s - 2 ^ m < 2 ^ m := by
          have h2 : 2 ^ (m + 1) = 2 ^ m * 2 := Nat.pow_succ 2 m
          omega
        have htb_sub : ∀ j, j < m → (s - 2 ^ m).testBit j = s.testBit j := by
          intro j hj
          have hadd := Nat.testBit_two_pow_add_gt hj (s - 2 ^ m)
          rw [Nat.add_comm, Nat.sub_add_cancel hge] at hadd
          exact hadd.symm
        have hpop_sub : popcount (s - 2 ^ m) m = t := by
          have aux : ∀ n, n ≤ m → popcount (s - 2 ^ m) n = popcount s n := by
            intro n; induction n with
            | zero => intro _; rfl
            | succ n ihn =>
              intro hn
              simp only [popcount, ihn (by omega), htb_sub n (by omega)]
          rw [aux m (Nat.le_refl m)]; omega
        have hs_eq : sub ||| s = (sub ||| 2 ^ m) ||| (s - 2 ^ m) := by
          apply Nat.eq_of_testBit_eq
          intro j
          simp only [Nat.testBit_or, Nat.testBit_two_pow]
          by_cases hjm : j = m
          · subst hjm
            have h0 := Nat.testBit_lt_two_pow hsm
            simp [hb, h0]
          · by_cases hlt : j < m
            · have hmj : m ≠ j := Ne.symm hjm
              simp [hmj, htb_sub j hlt]
            · have hmj : m ≠ j := Ne.symm hjm
              have hlt1 : s < 2 ^ j := Nat.lt_of_lt_of_le hs (Nat.pow_le_pow_right (by omega) (by omega))
              have hlt2 : s - 2 ^ m < 2 ^ j := Nat.lt_of_lt_of_le hsm (Nat.pow_le_pow_right (by omega) (by omega))
              simp [hmj, Nat.testBit_lt_two_pow hlt1, Nat.testBit_lt_two_pow hlt2]
        rw [hs_eq]
        exact ih m (sub ||| 2 ^ m) h.2 (s - 2 ^ m) hsm hpop_sub

/-- Main soundness theorem for (v, k, t) covering designs! -/
theorem covering_of_checkDesign (v k t : Nat) (blocks : List Nat) (h : checkDesign v k t blocks = true) :
    (∀ b ∈ blocks, b < 2 ^ v ∧ popcount b v = k) ∧
    (∀ s, s < 2 ^ v → popcount s v = t → ∃ b, b ∈ blocks ∧ (b &&& s) = s) := by
  unfold checkDesign at h
  simp only [Bool.and_eq_true] at h
  constructor
  · intro b hb
    unfold validBlocks at h
    have h1 := List.all_eq_true.mp h.1 b hb
    simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at h1
    exact h1
  · intro s hs hpop
    have h2 := checkSubsets_sound blocks t v 0 h.2 s hs hpop
    simpa [Nat.zero_or] using h2

-- Sanity check: Fano plane C(7, 3, 2) = 7 blocks ({0,1,2},{0,3,4},{0,5,6},{1,3,5},{1,4,6},{2,3,6},{2,4,5}), and removing 1 block fails!
theorem fano7 : checkDesign 7 3 2 [7, 25, 97, 42, 82, 76, 52] = true := by decide +kernel
theorem fano7_bad : checkDesign 7 3 2 [7, 25, 97, 42, 82, 76] = false := by decide +kernel

end CoverDesign
