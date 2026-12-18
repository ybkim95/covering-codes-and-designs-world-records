/-
SyndromeCov.lean — Core Lean 4 (no Mathlib, no native_decide, no sorry).
Formally verifies t-coset systematic linear binary covering codes C(r, A, L) of length n = r + |A|,
size |L| * 2^|A|, and covering radius R, using Horner's method on GMP bitsets of size 2^r.
-/
import CovCode

namespace SyndromeCov
open CovCode

/-- Syndrome of the information part u < 2^|A| under parity-check submatrix A. -/
def synA : List Nat → Nat → Nat
  | [], _ => 0
  | a :: rest, u => (if u.testBit 0 then a else 0) ^^^ synA rest (u >>> 1)

/-- Canonical systematic encoder: given leader l < 2^r and message u < 2^|A|, returns codeword < 2^(r + |A|). -/
def encode (r : Nat) (A : List Nat) (l u : Nat) : Nat :=
  (l ^^^ synA A u) + u * 2 ^ r

/-- XOR-shift every position in bitset D (positions < 2^r) by c using bits 0..m-1 of c. -/
noncomputable def xorShiftAux (r c : Nat) : Nat → Nat → Nat
  | 0, D => D
  | m + 1, D =>
    let D' := xorShiftAux r c m D
    if c.testBit m then fl r m D' else D'

noncomputable def xorShift (r c D : Nat) : Nat :=
  xorShiftAux r c r D

/-- DP update for adding one column `a` of A to a list of bitsets [dp_0, dp_1, ..., dp_R]. -/
noncomputable def dpStepAux (r a prev : Nat) : List Nat → List Nat
  | [] => []
  | cur :: rest => (cur ||| xorShift r a prev) :: dpStepAux r a cur rest

noncomputable def dpStep (r a : Nat) : List Nat → List Nat
  | [] => []
  | d0 :: rest => d0 :: dpStepAux r a d0 rest

/-- Build [dp_0, ..., dp_R] after processing all columns of A (right-to-left) starting from dp_0 = cm L. -/
noncomputable def buildDP (r R : Nat) (A L : List Nat) : List Nat :=
  A.foldr (fun a dp => dpStep r a dp) (cm L :: List.replicate R 0)

/-- Horner dilation on reversed DP list [dp_R, dp_{R-1}, ..., dp_0]:
    each element at index idx gets dilated up to idx times by I_r. -/
noncomputable def hornerAux (r : Nat) : List Nat → Nat
  | [] => 0
  | [d] => d
  | d :: rest => rdAux r (hornerAux r rest) r ||| d

/-- Full kernel-decidable syndrome covering checker for systematic [r+|A|, |A|] + t cosets L. -/
noncomputable def synCheck (r R : Nat) (A L : List Nat) : Bool :=
  let mask := 2 ^ (2 ^ r) - 1
  Nat.beq (hornerAux r (buildDP r R A L).reverse &&& mask) mask

-- ============================================================================
-- Helper lemmas for Nat bits, XOR, synA, encode, and Hamming distance
-- ============================================================================

theorem nat_xor_left_comm (a b c : Nat) : a ^^^ (b ^^^ c) = b ^^^ (a ^^^ c) := by
  rw [← Nat.xor_assoc, Nat.xor_comm a b, Nat.xor_assoc]

theorem synA_lt (r : Nat) : ∀ (A : List Nat) (u : Nat), (∀ a ∈ A, a < 2 ^ r) → synA A u < 2 ^ r
  | [], _, _ => by simp [synA]; exact Nat.two_pow_pos r
  | a :: rest, u, h => by
    simp only [synA]
    have ha : a < 2 ^ r := h a (List.mem_cons_self ..)
    have hrest : synA rest (u >>> 1) < 2 ^ r :=
      synA_lt r rest (u >>> 1) (fun x hx => h x (List.mem_cons_of_mem a hx))
    split
    · exact Nat.xor_lt_two_pow ha hrest
    · exact Nat.xor_lt_two_pow (Nat.two_pow_pos r) hrest

theorem synA_xor : ∀ (A : List Nat) (u v : Nat), synA A (u ^^^ v) = synA A u ^^^ synA A v
  | [], _, _ => by simp [synA]
  | a :: rest, u, v => by
    simp only [synA, Nat.testBit_xor, Nat.shiftRight_xor_distrib, synA_xor rest]
    cases u.testBit 0 <;> cases v.testBit 0
    · simp only [Bool.xor_false, Bool.false_eq_true, ↓reduceIte, Nat.zero_xor]
    · simp only [Bool.false_xor, Bool.false_eq_true, ↓reduceIte, Nat.zero_xor]
      exact nat_xor_left_comm _ _ _
    · simp only [Bool.xor_false, Bool.false_eq_true, ↓reduceIte, Nat.zero_xor]
      rw [Nat.xor_assoc]
    · simp only [Bool.xor_self, Bool.false_eq_true, ↓reduceIte, Nat.zero_xor]
      rw [Nat.xor_assoc, nat_xor_left_comm (synA rest (u >>> 1)) a, ← Nat.xor_assoc, Nat.xor_self, Nat.zero_xor]

theorem encode_lt (r : Nat) (A : List Nat) (hA : ∀ a ∈ A, a < 2 ^ r)
    {l u : Nat} (hl : l < 2 ^ r) (hu : u < 2 ^ A.length) :
    encode r A l u < 2 ^ (r + A.length) := by
  unfold encode
  have hs : l ^^^ synA A u < 2 ^ r := Nat.xor_lt_two_pow hl (synA_lt r A u hA)
  have hpow : 2 ^ (r + A.length) = 2 ^ A.length * 2 ^ r := by
    rw [Nat.pow_add, Nat.mul_comm]
  rw [hpow]
  have hmul : (u + 1) * 2 ^ r ≤ 2 ^ A.length * 2 ^ r := Nat.mul_le_mul_right _ hu
  rw [Nat.add_mul, Nat.one_mul] at hmul
  omega

theorem encode_div (r : Nat) (A : List Nat) (hA : ∀ a ∈ A, a < 2 ^ r)
    {l u : Nat} (hl : l < 2 ^ r) :
    encode r A l u / 2 ^ r = u := by
  unfold encode
  have hs : l ^^^ synA A u < 2 ^ r := Nat.xor_lt_two_pow hl (synA_lt r A u hA)
  have hpos : 0 < 2 ^ r := Nat.two_pow_pos r
  rw [Nat.add_mul_div_right _ _ hpos, Nat.div_eq_of_lt hs, Nat.zero_add]

theorem encode_mod (r : Nat) (A : List Nat) (hA : ∀ a ∈ A, a < 2 ^ r)
    {l u : Nat} (hl : l < 2 ^ r) :
    encode r A l u % 2 ^ r = l ^^^ synA A u := by
  unfold encode
  have hs : l ^^^ synA A u < 2 ^ r := Nat.xor_lt_two_pow hl (synA_lt r A u hA)
  rw [Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hs]

/-- Injectivity of `encode`: distinct (l, u) pairs produce strictly distinct codewords!
    Hence {encode r A l u | l ∈ L, u < 2^|A|} has exact cardinality |L| * 2^|A|. -/
theorem encode_injective (r : Nat) (A : List Nat) (hA : ∀ a ∈ A, a < 2 ^ r)
    {l1 l2 u1 u2 : Nat} (hl1 : l1 < 2 ^ r) (hl2 : l2 < 2 ^ r)
    (heq : encode r A l1 u1 = encode r A l2 u2) :
    l1 = l2 ∧ u1 = u2 := by
  have hu : u1 = u2 := by
    have h1 := congrArg (· / 2 ^ r) heq
    rw [encode_div r A hA hl1, encode_div r A hA hl2] at h1
    exact h1
  subst hu
  have hm := congrArg (· % 2 ^ r) heq
  rw [encode_mod r A hA hl1, encode_mod r A hA hl2] at hm
  have hl : l1 = l2 := by
    have h2 := congrArg (· ^^^ synA A u1) hm
    simp [Nat.xor_assoc, Nat.xor_self, Nat.xor_zero] at h2
    exact h2
  exact ⟨hl, rfl⟩

theorem dst_eq_of_testBit (y1 c1 y2 c2 : Nat) :
    ∀ n, (∀ j, j < n → (y1.testBit j = c1.testBit j ↔ y2.testBit j = c2.testBit j)) →
    dst y1 c1 n = dst y2 c2 n
  | 0, _ => rfl
  | n + 1, h => by
    simp only [dst]
    have ih := dst_eq_of_testBit y1 c1 y2 c2 n (fun j hj => h j (by omega))
    have hn := h n (Nat.lt_succ_self n)
    rw [ih]
    by_cases h1 : y1.testBit n = c1.testBit n
    · have h2 := hn.mp h1; simp [h1, h2]
    · have h2 : ¬ (y2.testBit n = c2.testBit n) := fun hc => h1 (hn.mpr hc)
      simp [h1, h2]

theorem dst_add (y c r : Nat) : ∀ k,
    dst y c (r + k) = dst (y % 2 ^ r) (c % 2 ^ r) r + dst (y / 2 ^ r) (c / 2 ^ r) k
  | 0 => by
    simp only [Nat.add_zero, dst]
    apply dst_eq_of_testBit
    intro j hj
    rw [Nat.testBit_mod_two_pow, Nat.testBit_mod_two_pow]
    simp [hj]
  | k + 1 => by
    rw [← Nat.add_assoc, dst, dst, dst_add y c r k]
    have h1 : y.testBit (r + k) = (y / 2 ^ r).testBit k := by
      rw [← Nat.shiftRight_eq_div_pow, Nat.testBit_shiftRight]
    have h2 : c.testBit (r + k) = (c / 2 ^ r).testBit k := by
      rw [← Nat.shiftRight_eq_div_pow, Nat.testBit_shiftRight]
    rw [h1, h2]
    omega

theorem dst_comm (y c : Nat) : ∀ n, dst y c n = dst c y n
  | 0 => rfl
  | n + 1 => by
    simp only [dst, dst_comm y c n]
    cases y.testBit n <;> cases c.testBit n <;> rfl

theorem dst_xor_right (x y z : Nat) : ∀ n, dst (x ^^^ z) (y ^^^ z) n = dst x y n
  | 0 => rfl
  | n + 1 => by
    simp only [dst, dst_xor_right x y z n, Nat.testBit_xor]
    cases x.testBit n <;> cases y.testBit n <;> cases z.testBit n <;> rfl

theorem dst_zero_shift (u : Nat) (b : Bool) (k : Nat) :
    dst (2 * u + (if b then 1 else 0)) 0 (k + 1) = dst u 0 k + (if b then 1 else 0) := by
  have h := dst_add (2 * u + (if b then 1 else 0)) 0 1 k
  rw [Nat.add_comm 1 k] at h
  rw [h]
  cases b
  · simp only [Bool.false_eq_true, ↓reduceIte, Nat.add_zero, Nat.pow_one]
    have hdiv : (2 * u) / 2 = u := by omega
    have hmod : (2 * u) % 2 = 0 := by omega
    rw [hdiv, hmod, Nat.zero_div, Nat.zero_mod]
    have h0 : dst 0 0 1 = 0 := by decide
    omega
  · simp only [↓reduceIte, Nat.pow_one]
    have hdiv : (2 * u + 1) / 2 = u := by omega
    have hmod : (2 * u + 1) % 2 = 1 := by omega
    rw [hdiv, hmod, Nat.zero_div, Nat.zero_mod]
    have h1 : dst 1 0 1 = 1 := by decide
    omega

-- ============================================================================
-- Soundness of xorShift, dpStep, buildDP, hornerAux, and synCheck
-- ============================================================================

theorem testBit_fl_xor (r i D y : Nat) (h : (fl r i D).testBit y = true) :
    D.testBit (y ^^^ 2 ^ i) = true := by
  unfold fl at h
  simp only [Nat.testBit_or, Nat.testBit_shiftLeft, Nat.testBit_and, Nat.testBit_shiftRight, mk_spec] at h
  simp at h
  rcases h with ⟨hge, hD1, _, hb1⟩ | ⟨hD2, _, hb2⟩
  · have heq : y - 2 ^ i = y ^^^ 2 ^ i := by
      apply Nat.eq_of_testBit_eq
      intro j
      rw [Nat.testBit_xor, Nat.testBit_two_pow]
      by_cases hj : j = i
      · subst hj
        have hbit : ((y - 2 ^ j) + 2 ^ j).testBit j = true := by
          rw [Nat.testBit_eq_decide_div_mod_eq, Nat.add_div_right _ (Nat.two_pow_pos j)]
          have h0 : (y - 2 ^ j).testBit j = false := hb1
          rw [Nat.testBit_eq_decide_div_mod_eq] at h0
          simp at h0 ⊢; omega
        rw [Nat.sub_add_cancel hge] at hbit
        simp [hb1, hbit]
      · have h7 := tb_add_pow (y - 2 ^ i) i j hb1 hj
        rw [Nat.sub_add_cancel hge] at h7
        have hj' : i ≠ j := Ne.symm hj
        simp [hj', h7]
    rwa [← heq]
  · have heq : 2 ^ i + y = y ^^^ 2 ^ i := by
      apply Nat.eq_of_testBit_eq
      intro j
      rw [Nat.testBit_xor, Nat.testBit_two_pow]
      by_cases hj : j = i
      · subst hj
        have hbit : (2 ^ j + y).testBit j = true := by
          rw [Nat.add_comm, Nat.testBit_eq_decide_div_mod_eq, Nat.add_div_right _ (Nat.two_pow_pos j)]
          have h0 : y.testBit j = false := hb2
          rw [Nat.testBit_eq_decide_div_mod_eq] at h0
          simp at h0 ⊢; omega
        simp [hb2, hbit]
      · rw [Nat.add_comm]
        have h7 := tb_add_pow y i j hb2 hj
        have hj' : i ≠ j := Ne.symm hj
        simp [hj', h7]
    rwa [← heq]

theorem xorShiftAux_sound (r c : Nat) : ∀ m D y,
    (xorShiftAux r c m D).testBit y = true →
    D.testBit (y ^^^ (c % 2 ^ m)) = true
  | 0, D, y, h => by
    simp only [Nat.pow_zero, Nat.mod_one, Nat.xor_zero]
    exact h
  | m + 1, D, y, h => by
    simp only [xorShiftAux] at h
    have hmod : c % 2 ^ (m + 1) = (c % 2 ^ m) ^^^ (if c.testBit m then 2 ^ m else 0) := by
      apply Nat.eq_of_testBit_eq
      intro j
      rw [Nat.testBit_mod_two_pow, Nat.testBit_xor, Nat.testBit_mod_two_pow]
      by_cases hjm : j = m
      · subst hjm
        cases hc : c.testBit j <;> simp
      · have hmj : m ≠ j := Ne.symm hjm
        by_cases hlt : j < m
        · have hlt2 : j < m + 1 := by omega
          cases hc : c.testBit m <;> simp [hlt, hlt2, hmj]
        · have hlt2 : ¬ (j < m + 1) := by omega
          cases hc : c.testBit m <;> simp [hlt, hlt2, hmj]
    rw [hmod]
    split at h
    · rename_i hbit
      have hD' := testBit_fl_xor r m _ y h
      have ih := xorShiftAux_sound r c m D (y ^^^ 2 ^ m) hD'
      have hx : y ^^^ (c % 2 ^ m ^^^ 2 ^ m) = (y ^^^ 2 ^ m) ^^^ c % 2 ^ m := by
        rw [Nat.xor_comm (c % 2 ^ m) (2 ^ m), Nat.xor_assoc]
      simpa [hbit, hx] using ih
    · rename_i hbit
      have hbf : c.testBit m = false := Bool.eq_false_iff.mpr hbit
      have ih := xorShiftAux_sound r c m D y h
      simpa [hbf, Nat.xor_zero] using ih

theorem xorShift_sound (r c D y : Nat) (hc : c < 2 ^ r) (h : (xorShift r c D).testBit y = true) :
    D.testBit (y ^^^ c) = true := by
  have h1 := xorShiftAux_sound r c r D y h
  rwa [Nat.mod_eq_of_lt hc] at h1

-- Length & indexing of dpStep
theorem dpStepAux_length (r a prev : Nat) : ∀ xs, (dpStepAux r a prev xs).length = xs.length
  | [] => rfl
  | _ :: rest => by simp [dpStepAux, dpStepAux_length r a _ rest]

theorem dpStep_length (r a : Nat) : ∀ xs, (dpStep r a xs).length = xs.length
  | [] => rfl
  | _ :: rest => by simp [dpStep, dpStepAux_length]

theorem buildDP_length (r R : Nat) (A L : List Nat) : (buildDP r R A L).length = R + 1 := by
  induction A with
  | nil => simp [buildDP]
  | cons a rest ih =>
    change (dpStep r a (buildDP r R rest L)).length = R + 1
    rw [dpStep_length, ih]

theorem dpStepAux_getD (r a prev : Nat) : ∀ xs d,
    (dpStepAux r a prev xs).getD d 0 =
      if d < xs.length then xs.getD d 0 ||| xorShift r a (if d = 0 then prev else xs.getD (d - 1) 0) else 0
  | [], d => by simp [dpStepAux]
  | cur :: rest, 0 => by simp [dpStepAux]
  | cur :: rest, d + 1 => by
    simp only [dpStepAux, List.getD_cons_succ, List.length_cons]
    rw [dpStepAux_getD r a cur rest d]
    by_cases hd : d < rest.length
    · have hd1 : d + 1 < rest.length + 1 := by omega
      cases d with
      | zero => simp [hd, hd1]
      | succ d' => simp [hd, hd1]
    · have hd1 : ¬ (d + 1 < rest.length + 1) := by omega
      simp [hd, hd1]

theorem dpStep_getD_bit (r a : Nat) (xs : List Nat) (d s : Nat)
    (h : ((dpStep r a xs).getD d 0).testBit s = true) :
    (xs.getD d 0).testBit s = true ∨ (0 < d ∧ (xorShift r a (xs.getD (d - 1) 0)).testBit s = true) := by
  cases xs with
  | nil => simp [dpStep] at h
  | cons d0 rest =>
    cases d with
    | zero =>
      simp [dpStep] at h
      exact Or.inl h
    | succ d' =>
      simp only [dpStep, List.getD_cons_succ] at h
      rw [dpStepAux_getD] at h
      split at h
      · rw [Nat.testBit_or, Bool.or_eq_true] at h
        rcases h with h1 | h2
        · exact Or.inl h1
        · cases d' with
          | zero => exact Or.inr ⟨Nat.zero_lt_succ 0, by simpa using h2⟩
          | succ d'' => exact Or.inr ⟨Nat.zero_lt_succ _, by simpa using h2⟩
      · simp at h

def DPInv (A L : List Nat) (dp : List Nat) : Prop :=
  ∀ d s, (dp.getD d 0).testBit s = true →
    ∃ l u, l ∈ L ∧ u < 2 ^ A.length ∧ dst u 0 A.length ≤ d ∧ s = l ^^^ synA A u

theorem buildDP_sound (r R : Nat) (A L : List Nat) (hA : ∀ a ∈ A, a < 2 ^ r) :
    DPInv A L (buildDP r R A L) := by
  induction A with
  | nil =>
    intro d s h
    simp only [buildDP, List.foldr_nil] at h
    cases d with
    | zero =>
      simp only [List.getD_cons_zero] at h
      exact ⟨s, 0, cm_sound L s h, by simp, by simp [dst], by simp [synA]⟩
    | succ d' =>
      simp only [List.getD_cons_succ] at h
      have h0 : (List.replicate R 0).getD d' 0 = 0 := by
        rw [List.getD_eq_getElem?_getD]
        by_cases hd : d' < R
        · simp [hd]
        · simp [hd]
      rw [h0] at h
      simp at h
  | cons a rest ih =>
    have ha : a < 2 ^ r := hA a (List.mem_cons_self ..)
    have hrest := ih (fun x hx => hA x (List.mem_cons_of_mem a hx))
    intro d s h
    simp only [buildDP, List.foldr_cons] at h
    rcases dpStep_getD_bit r a (buildDP r R rest L) d s h with h1 | ⟨hpos, h2⟩
    · obtain ⟨l, u, hl, hu, hdst, hs⟩ := hrest d s h1
      refine ⟨l, 2 * u, hl, ?_, ?_, ?_⟩
      · simp only [List.length_cons, Nat.pow_succ]; omega
      · have hd := dst_zero_shift u false rest.length
        simp only [Bool.false_eq_true, ↓reduceIte, Nat.add_zero] at hd
        simp only [List.length_cons, hd]; exact hdst
      · simp only [synA]
        have htb : (2 * u).testBit 0 = false := by simp [Nat.testBit_zero]
        have hsh : (2 * u) >>> 1 = u := by rw [Nat.shiftRight_eq_div_pow, Nat.pow_one]; omega
        rw [htb, hsh]; simpa using hs
    · have h3 := xorShift_sound r a _ s ha h2
      obtain ⟨l, u, hl, hu, hdst, hs⟩ := hrest (d - 1) (s ^^^ a) h3
      refine ⟨l, 2 * u + 1, hl, ?_, ?_, ?_⟩
      · simp only [List.length_cons, Nat.pow_succ]; omega
      · have hd := dst_zero_shift u true rest.length
        simp only [↓reduceIte] at hd
        simp only [List.length_cons, hd]; omega
      · simp only [synA]
        have htb : (2 * u + 1).testBit 0 = true := by simp [Nat.testBit_zero]
        have hsh : (2 * u + 1) >>> 1 = u := by rw [Nat.shiftRight_eq_div_pow, Nat.pow_one]; omega
        rw [htb, hsh]
        simp only [↓reduceIte]
        have h4 := congrArg (· ^^^ a) hs
        simp [Nat.xor_assoc, Nat.xor_self, Nat.xor_zero] at h4
        rw [h4, Nat.xor_comm (synA rest u) a]

theorem hornerAux_sound (r : Nat) : ∀ xs s,
    (hornerAux r xs).testBit s = true →
    ∃ idx s0, idx < xs.length ∧ (xs.getD idx 0).testBit s0 = true ∧ dst s s0 r ≤ idx
  | [], s, h => by simp [hornerAux] at h
  | [d], s, h => by
    simp only [hornerAux] at h
    exact ⟨0, s, by simp, by simpa using h, by rw [dst_self]; exact Nat.le_refl 0⟩
  | d :: x :: rest, s, h => by
    simp only [hornerAux, Nat.testBit_or, Bool.or_eq_true] at h
    rcases h with h1 | h2
    · rcases rdAux_sound r (hornerAux r (x :: rest)) s r h1 with hstay | ⟨i, y', hy', hag⟩
      · obtain ⟨idx, s0, hlt, hget, hdst⟩ := hornerAux_sound r (x :: rest) s hstay
        exact ⟨idx + 1, s0, by simp; omega, by simpa using hget, by omega⟩
      · obtain ⟨idx, s0, hlt, hget, hdst⟩ := hornerAux_sound r (x :: rest) y' hy'
        have hflip := (dst_flip s y' s0 i hag r).1
        exact ⟨idx + 1, s0, by simp; omega, by simpa using hget, by omega⟩
    · exact ⟨0, s, by simp, by simpa using h2, by rw [dst_self]; exact Nat.le_refl 0⟩

/-- Main soundness theorem for systematic linear / t-coset covering codes! -/
theorem cover_of_synCheck (r R : Nat) (A L : List Nat)
    (hA : ∀ a ∈ A, a < 2 ^ r) (hL : ∀ l ∈ L, l < 2 ^ r)
    (hchk : synCheck r R A L = true) :
    ∀ y, y < 2 ^ (r + A.length) →
      ∃ l u, l ∈ L ∧ u < 2 ^ A.length ∧ dst y (encode r A l u) (r + A.length) ≤ R := by
  intro y hy
  let y1 := y % 2 ^ r
  let y2 := y / 2 ^ r
  have hy1 : y1 < 2 ^ r := Nat.mod_lt y (Nat.two_pow_pos r)
  have hy2 : y2 < 2 ^ A.length := by
    have hpow : 2 ^ (r + A.length) = 2 ^ r * 2 ^ A.length := Nat.pow_add 2 r A.length
    rw [hpow] at hy
    exact Nat.div_lt_of_lt_mul hy
  let s := y1 ^^^ synA A y2
  have hs_lt : s < 2 ^ r := Nat.xor_lt_two_pow hy1 (synA_lt r A y2 hA)
  unfold synCheck at hchk
  have heq := Nat.eq_of_beq_eq_true hchk
  have hbit : (hornerAux r (buildDP r R A L).reverse).testBit s = true := by
    have h8 := congrArg (fun z => Nat.testBit z s) heq
    simp only [Nat.testBit_and, Nat.testBit_two_pow_sub_one] at h8
    simp [hs_lt] at h8
    exact h8
  obtain ⟨idx, s0, hidx_lt, hrev_get, hdst_s⟩ := hornerAux_sound r _ s hbit
  have hlen : (buildDP r R A L).length = R + 1 := buildDP_length r R A L
  rw [List.length_reverse, hlen] at hidx_lt
  have hdp_get : ((buildDP r R A L).getD (R - idx) 0).testBit s0 = true := by
    have hrev : (buildDP r R A L).reverse.getD idx 0 = (buildDP r R A L).getD (R - idx) 0 := by
      have hidx1 : idx < (buildDP r R A L).reverse.length := by rw [List.length_reverse, hlen]; exact hidx_lt
      have hidx2 : R - idx < (buildDP r R A L).length := by omega
      rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD,
          List.getElem?_eq_getElem hidx1, List.getElem?_eq_getElem hidx2]
      simp only [Option.getD_some, List.getElem_reverse]
      congr 1; omega
    rwa [hrev] at hrev_get
  obtain ⟨l, e2, hl, he2_lt, hdst_e2, hs0⟩ := buildDP_sound r R A L hA (R - idx) s0 hdp_get
  let u := y2 ^^^ e2
  have hu_lt : u < 2 ^ A.length := Nat.xor_lt_two_pow hy2 he2_lt
  have hl_lt : l < 2 ^ r := hL l hl
  refine ⟨l, u, hl, hu_lt, ?_⟩
  rw [dst_add y (encode r A l u) r A.length]
  rw [encode_div r A hA hl_lt, encode_mod r A hA hl_lt]
  have hd2 : dst y2 u A.length = dst e2 0 A.length := by
    change dst y2 (y2 ^^^ e2) A.length = dst e2 0 A.length
    have h1 := dst_xor_right y2 (y2 ^^^ e2) y2 A.length
    rw [Nat.xor_self, Nat.xor_comm y2 e2, Nat.xor_assoc, Nat.xor_self, Nat.xor_zero] at h1
    rw [Nat.xor_comm y2 e2, ← h1, dst_comm]
  have hd1 : dst y1 (l ^^^ synA A u) r = dst s s0 r := by
    change dst y1 (l ^^^ synA A (y2 ^^^ e2)) r = dst (y1 ^^^ synA A y2) s0 r
    rw [synA_xor A y2 e2, ← dst_xor_right y1 (l ^^^ (synA A y2 ^^^ synA A e2)) (synA A y2) r]
    congr 1
    rw [hs0, Nat.xor_assoc, Nat.xor_comm (synA A y2) (synA A e2), Nat.xor_assoc, Nat.xor_self, Nat.xor_zero]
  rw [hd1, hd2]
  omega

-- Kernel sanity checks (Hamming [7,4] code: r=3, k=4, R=1, A=[3,5,6,7], L=[0])
theorem ham7_syn : synCheck 3 1 [3, 5, 6, 7] [0] = true := by decide +kernel
theorem ham7_syn_bad : synCheck 3 1 [3, 5, 6, 0] [0] = false := by decide +kernel

end SyndromeCov
