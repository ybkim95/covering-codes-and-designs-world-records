/-
ADSCov.lean — Core Lean 4 (no Mathlib, no sorry, no native_decide).
Formally proves the Amalgamated Direct Sum (ADS) theorem with the length-3 repetition code Rep(3) = {000, 111}:
If a code C ⊆ F_2^n is normal on coordinate 0 with radius R (for every y < 2^n, there exist c0, c1 ∈ C
with bit 0 equal to 0 and 1 respectively such that dst y c0 n + dst y c1 n ≤ 2R + 1),
then extending every codeword by repeating bit 0 at bits n and n+1 yields an INJECTIVE code of the SAME size
that is normal on coordinate 0 with length n + 2 and radius R + 1.

By induction on t : Nat, this yields an INFINITE FAMILY of formally verified covering codes:
  ∀ t : Nat, K(n + 2*t, R + t) ≤ |C| !
-/
import CovCode

namespace ADSCov
open CovCode

/-- Append two copies of bit 0 of c at bit positions n and n+1. -/
def ext1 (n c : Nat) : Nat :=
  c + if c.testBit 0 then 2 ^ n + 2 ^ (n + 1) else 0

/-- Iterate ext1 t times starting from length n. -/
def extIter (n : Nat) : Nat → Nat → Nat
  | 0, c => c
  | t + 1, c => ext1 (n + 2 * t) (extIter n t c)

/-- A predicate P on words < 2^n is normal on coordinate 0 at radius R. -/
def IsNormal0 (n R : Nat) (P : Nat → Prop) : Prop :=
  (∀ c, P c → c < 2 ^ n) ∧
  ∀ y, y < 2 ^ n →
    ∃ c0 c1, P c0 ∧ P c1 ∧ c0.testBit 0 = false ∧ c1.testBit 0 = true ∧
      dst y c0 n + dst y c1 n ≤ 2 * R + 1

/-- Any normal code of radius R is a covering code of radius R. -/
theorem cover_of_normal0 {n R : Nat} {P : Nat → Prop} (h : IsNormal0 n R P) :
    ∀ y, y < 2 ^ n → ∃ c, P c ∧ dst y c n ≤ R := by
  intro y hy
  obtain ⟨c0, c1, hc0, hc1, _, _, hsum⟩ := h.2 y hy
  by_cases hle : dst y c0 n ≤ R
  · exact ⟨c0, hc0, hle⟩
  · exact ⟨c1, hc1, by omega⟩

theorem ext1_lt {n c : Nat} (hc : c < 2 ^ n) : ext1 n c < 2 ^ (n + 2) := by
  unfold ext1
  have h1 : 2 ^ (n + 1) = 2 * 2 ^ n := by rw [Nat.pow_succ, Nat.mul_comm]
  have h2 : 2 ^ (n + 2) = 4 * 2 ^ n := by
    rw [show n + 2 = (n + 1) + 1 by omega, Nat.pow_succ, h1]; omega
  split <;> omega

theorem ext1_mod {n c : Nat} (hc : c < 2 ^ n) : ext1 n c % 2 ^ n = c := by
  unfold ext1
  split
  · have h1 : 2 ^ n + 2 ^ (n + 1) = 3 * 2 ^ n := by rw [Nat.pow_succ]; omega
    rw [h1, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hc]
  · simp [Nat.mod_eq_of_lt hc]

theorem ext1_injective {n c1 c2 : Nat} (h1 : c1 < 2 ^ n) (h2 : c2 < 2 ^ n)
    (heq : ext1 n c1 = ext1 n c2) : c1 = c2 := by
  have hm := congrArg (· % 2 ^ n) heq
  rwa [ext1_mod h1, ext1_mod h2] at hm

theorem ext1_testBit_lt {n c j : Nat} (hc : c < 2 ^ n) (hj : j < n) :
    (ext1 n c).testBit j = c.testBit j := by
  have hm := ext1_mod hc
  have h1 := Nat.testBit_mod_two_pow (ext1 n c) n j
  rw [hm] at h1
  have h2 := Nat.testBit_mod_two_pow c n j
  rw [Nat.mod_eq_of_lt hc] at h2
  simp [hj] at h1 h2
  rw [← h1]

theorem ext1_testBit_n {n c : Nat} (hc : c < 2 ^ n) :
    (ext1 n c).testBit n = c.testBit 0 := by
  unfold ext1
  have hpos : 0 < 2 ^ n := Nat.two_pow_pos n
  rw [Nat.testBit_eq_decide_div_mod_eq]
  cases hb : c.testBit 0
  · simp only [Bool.false_eq_true, ↓reduceIte, Nat.add_zero, Nat.div_eq_of_lt hc]; decide
  · simp only [↓reduceIte]
    have h3 : 2 ^ n + 2 ^ (n + 1) = 3 * 2 ^ n := by rw [Nat.pow_succ]; omega
    rw [h3, Nat.add_mul_div_right _ _ hpos, Nat.div_eq_of_lt hc, Nat.zero_add]
    decide

theorem ext1_testBit_n1 {n c : Nat} (hc : c < 2 ^ n) :
    (ext1 n c).testBit (n + 1) = c.testBit 0 := by
  unfold ext1
  have hpos : 0 < 2 ^ (n + 1) := Nat.two_pow_pos (n + 1)
  have h1 : 2 ^ (n + 1) = 2 * 2 ^ n := by rw [Nat.pow_succ, Nat.mul_comm]
  rw [Nat.testBit_eq_decide_div_mod_eq]
  cases hb : c.testBit 0
  · simp only [Bool.false_eq_true, ↓reduceIte, Nat.add_zero]
    have hlt : c < 2 ^ (n + 1) := by omega
    rw [Nat.div_eq_of_lt hlt]; decide
  · simp only [↓reduceIte]
    have hsum : c + (2 ^ n + 2 ^ (n + 1)) = (c + 2 ^ n) + 1 * 2 ^ (n + 1) := by omega
    rw [hsum, Nat.add_mul_div_right _ _ hpos]
    have hlt : c + 2 ^ n < 2 ^ (n + 1) := by omega
    rw [Nat.div_eq_of_lt hlt, Nat.zero_add]
    decide

theorem dst_ext1_prefix (y n c : Nat) (hc : c < 2 ^ n) :
    ∀ m, m ≤ n → dst y (ext1 n c) m = dst (y % 2 ^ n) c m
  | 0, _ => rfl
  | m + 1, hm => by
    simp only [dst, dst_ext1_prefix y n c hc m (by omega)]
    have hjm : m < n := by omega
    rw [ext1_testBit_lt hc hjm, Nat.testBit_mod_two_pow]
    simp [hjm]

theorem dst_ext1 (y n c : Nat) (hc : c < 2 ^ n) :
    dst y (ext1 n c) (n + 2) =
      dst (y % 2 ^ n) c n +
      (if y.testBit n = c.testBit 0 then 0 else 1) +
      (if y.testBit (n + 1) = c.testBit 0 then 0 else 1) := by
  rw [show n + 2 = (n + 1) + 1 by omega, dst, dst, dst_ext1_prefix y n c hc n (Nat.le_refl n),
      ext1_testBit_n hc, ext1_testBit_n1 hc]

/-- Main 1-step ADS theorem: extending a normal (n, R) code gives a normal (n+2, R+1) code of equal size! -/
theorem normal0_ext1 {n R : Nat} (hn : 0 < n) {P : Nat → Prop} (h : IsNormal0 n R P) :
    IsNormal0 (n + 2) (R + 1) (fun z => ∃ c, P c ∧ z = ext1 n c) := by
  constructor
  · intro z ⟨c, hc, hz⟩
    rw [hz]; exact ext1_lt (h.1 c hc)
  · intro y _
    have hy0 : y % 2 ^ n < 2 ^ n := Nat.mod_lt y (Nat.two_pow_pos n)
    obtain ⟨c0, c1, hc0, hc1, hb0, hb1, hsum⟩ := h.2 (y % 2 ^ n) hy0
    have hlt0 := h.1 c0 hc0
    have hlt1 := h.1 c1 hc1
    refine ⟨ext1 n c0, ext1 n c1, ⟨c0, hc0, rfl⟩, ⟨c1, hc1, rfl⟩, ?_, ?_, ?_⟩
    · rw [ext1_testBit_lt hlt0 hn, hb0]
    · rw [ext1_testBit_lt hlt1 hn, hb1]
    · rw [dst_ext1 y n c0 hlt0, dst_ext1 y n c1 hlt1, hb0, hb1]
      cases y.testBit n <;> cases y.testBit (n + 1) <;> simp <;> omega

/-- Infinite family induction: ANY normal (n, M)R code proves K(n + 2*t, R + t) ≤ M for ALL t : Nat! -/
theorem normal0_extIter {n R : Nat} (hn : 0 < n) {P : Nat → Prop} (h : IsNormal0 n R P) :
    ∀ t : Nat, IsNormal0 (n + 2 * t) (R + t) (fun z => ∃ c, P c ∧ z = extIter n t c)
  | 0 => by
    simpa [extIter] using h
  | t + 1 => by
    have ih := normal0_extIter hn h t
    have hstep := normal0_ext1 (by omega : 0 < n + 2 * t) ih
    have heq_n : n + 2 * t + 2 = n + 2 * (t + 1) := by omega
    have heq_R : R + t + 1 = R + (t + 1) := by omega
    rw [heq_n, heq_R] at hstep
    constructor
    · intro z ⟨c, hc, hz⟩
      exact hstep.1 z ⟨extIter n t c, ⟨c, hc, rfl⟩, hz⟩
    · intro y hy
      obtain ⟨z0, z1, ⟨w0, ⟨c0, hc0, rfl⟩, rfl⟩, ⟨w1, ⟨c1, hc1, rfl⟩, rfl⟩, hb0, hb1, hsum⟩ := hstep.2 y hy
      exact ⟨extIter n (t + 1) c0, extIter n (t + 1) c1, ⟨c0, hc0, rfl⟩, ⟨c1, hc1, rfl⟩, hb0, hb1, hsum⟩

theorem extIter_lt {n c : Nat} (h : c < 2 ^ n) : ∀ t, extIter n t c < 2 ^ (n + 2 * t)
  | 0 => by simpa [extIter] using h
  | t + 1 => by
    have := ext1_lt (extIter_lt h t)
    rwa [show n + 2 * t + 2 = n + 2 * (t + 1) by omega] at this

theorem extIter_injective {n c1 c2 : Nat} (h1 : c1 < 2 ^ n) (h2 : c2 < 2 ^ n) :
    ∀ t, extIter n t c1 = extIter n t c2 → c1 = c2
  | 0, h => h
  | t + 1, h =>
    extIter_injective h1 h2 t (ext1_injective (extIter_lt h1 t) (extIter_lt h2 t) h)

/-- Kernel-decidable normality checker on coordinate 0 for explicit codes (e.g. K(20,6) <= 48):
    checks that every y < 2^n satisfies d(y, C0) + d(y, C1) <= 2R + 1. -/
noncomputable def norm0CheckAux (n R : Nat) (D0 D1 : Nat) : Nat → Nat
  | 0 => D0 &&& dil n D1 (2 * R + 1)
  | a + 1 => norm0CheckAux n R D0 D1 a ||| (dil n D0 (a + 1) &&& dil n D1 (2 * R + 1 - (a + 1)))

noncomputable def norm0Check (n R : Nat) (code : List Nat) : Bool :=
  let c0 := code.filter (fun c => !c.testBit 0)
  let c1 := code.filter (fun c => c.testBit 0)
  let mask := 2 ^ (2 ^ n) - 1
  Nat.beq (norm0CheckAux n R (cm c0) (cm c1) (2 * R + 1) &&& mask) mask

theorem norm0CheckAux_sound (n R D0 D1 y : Nat) :
    ∀ k, k ≤ 2 * R + 1 → (norm0CheckAux n R D0 D1 k).testBit y = true →
      ∃ c0 c1, D0.testBit c0 = true ∧ D1.testBit c1 = true ∧ dst y c0 n + dst y c1 n ≤ 2 * R + 1
  | 0, _, h => by
    simp only [norm0CheckAux, Nat.testBit_and, Bool.and_eq_true] at h
    obtain ⟨c1, hc1, hd1⟩ := dil_sound n D1 (2 * R + 1) y h.2
    exact ⟨y, c1, h.1, hc1, by rw [dst_self]; omega⟩
  | a + 1, hle, h => by
    simp only [norm0CheckAux, Nat.testBit_or, Bool.or_eq_true] at h
    rcases h with h1 | h2
    · exact norm0CheckAux_sound n R D0 D1 y a (by omega) h1
    · simp only [Nat.testBit_and, Bool.and_eq_true] at h2
      obtain ⟨c0, hc0, hd0⟩ := dil_sound n D0 (a + 1) y h2.1
      obtain ⟨c1, hc1, hd1⟩ := dil_sound n D1 (2 * R + 1 - (a + 1)) y h2.2
      exact ⟨c0, c1, hc0, hc1, by omega⟩

theorem normal0_of_norm0Check (n R : Nat) (code : List Nat)
    (hbd : ∀ c ∈ code, c < 2 ^ n) (hchk : norm0Check n R code = true) :
    IsNormal0 n R (· ∈ code) := by
  refine ⟨hbd, fun y hy => ?_⟩
  unfold norm0Check at hchk
  have heq := Nat.eq_of_beq_eq_true hchk
  have hb : (norm0CheckAux n R (cm (code.filter (fun c => !c.testBit 0)))
                               (cm (code.filter (fun c => c.testBit 0))) (2 * R + 1)).testBit y = true := by
    have h8 := congrArg (fun z => Nat.testBit z y) heq
    simp only [Nat.testBit_and, Nat.testBit_two_pow_sub_one, hy, decide_true, Bool.and_true] at h8
    exact h8
  obtain ⟨c0, c1, hc0, hc1, hsum⟩ := norm0CheckAux_sound n R _ _ y (2 * R + 1) (Nat.le_refl _) hb
  have hm0 := List.mem_filter.mp (cm_sound _ c0 hc0)
  have hm1 := List.mem_filter.mp (cm_sound _ c1 hc1)
  exact ⟨c0, c1, hm0.1, hm1.1, Bool.eq_false_iff.mpr (by simpa using hm0.2), hm1.2, hsum⟩

end ADSCov
