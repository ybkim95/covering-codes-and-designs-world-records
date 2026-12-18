/-
CovCode.lean (D3 step 17, 12 Dec 2026). Core Lean 4 only (no Mathlib).
Binary covering codes: a word of F_2^n is a Nat y < 2^n (bit j = coordinate j).
`dst y c n` = number of coordinates j < n where y and c differ (Hamming distance).
`check n R code` is a bitset computation (positions = words of F_2^n): start from the set of codewords
and apply R rounds of "flip one coordinate" dilation; it returns true iff every position < 2^n is reached.
`cover_of_check` proves: check n R code = true -> every y < 2^n is within distance R of a codeword.
-/
namespace CovCode

/-- Hamming distance on the first n coordinates. -/
def dst (y c : Nat) : Nat → Nat
  | 0 => 0
  | n+1 => dst y c n + (if y.testBit n = c.testBit n then 0 else 1)

/-- Bitset of positions p < 2^(i+1+k) whose bit i is 0. -/
noncomputable def mk (i : Nat) : Nat → Nat :=
  Nat.rec (motive := fun _ => Nat) (2 ^ (2 ^ i) - 1) (fun k m => m ||| (m <<< 2 ^ (i + 1 + k)))

/-- Flip coordinate i of every position in the bitset D (positions < 2^n). -/
noncomputable def fl (n i D : Nat) : Nat :=
  ((D &&& mk i (n - (i + 1))) <<< 2 ^ i) ||| ((D >>> 2 ^ i) &&& mk i (n - (i + 1)))

/-- D together with its flips in coordinates 0..m-1. -/
noncomputable def rdAux (n D : Nat) : Nat → Nat :=
  Nat.rec (motive := fun _ => Nat) D (fun i acc => acc ||| fl n i D)

/-- k rounds of one-coordinate dilation. -/
noncomputable def dil (n D : Nat) : Nat → Nat :=
  Nat.rec (motive := fun _ => Nat) D (fun _ acc => rdAux n acc n)

/-- Bitset of the codewords. -/
noncomputable def cm (l : List Nat) : Nat :=
  List.rec (motive := fun _ => Nat) 0 (fun c _ ih => 2 ^ c ||| ih) l

/-- The checker: all 2^n positions are within R flips of a codeword. -/
noncomputable def check (n R : Nat) (code : List Nat) : Bool :=
  Nat.beq (dil n (cm code) R &&& (2 ^ (2 ^ n) - 1)) (2 ^ (2 ^ n) - 1)

theorem mk_spec (i : Nat) : ∀ k y, (mk i k).testBit y = (decide (y < 2 ^ (i + 1 + k)) && !y.testBit i) := by
  intro k
  induction k with
  | zero =>
    intro y
    show (2 ^ (2 ^ i) - 1).testBit y = (decide (y < 2 ^ (i + 1 + 0)) && !y.testBit i)
    rw [Nat.testBit_two_pow_sub_one]
    have h2 : 2 ^ (i + 1 + 0) = 2 ^ i * 2 := by rw [Nat.add_zero, Nat.pow_succ]
    rw [h2]
    by_cases hy : y < 2 ^ i
    · have hb := Nat.testBit_lt_two_pow hy
      have h3 : y < 2 ^ i * 2 := by omega
      simp [hy, hb, h3]
    · have hle : 2 ^ i ≤ y := by omega
      by_cases hy2 : y < 2 ^ i * 2
      · have hb := Nat.testBit_of_two_pow_le_and_two_pow_add_one_gt hle (by rw [Nat.pow_succ]; exact hy2)
        simp [hy, hb]
      · simp [hy, hy2]
  | succ k ih =>
    intro y
    show (mk i k ||| (mk i k <<< 2 ^ (i + 1 + k))).testBit y
        = (decide (y < 2 ^ (i + 1 + (k + 1))) && !y.testBit i)
    simp only [Nat.testBit_or, Nat.testBit_shiftLeft, ih]
    have hP : 2 ^ (i + 1 + (k + 1)) = 2 ^ (i + 1 + k) * 2 := by
      rw [show i + 1 + (k + 1) = (i + 1 + k) + 1 by omega, Nat.pow_succ]
    rw [hP]
    have hlt : i < i + 1 + k := by omega
    by_cases hy : y < 2 ^ (i + 1 + k)
    · have h1 : ¬ (2 ^ (i + 1 + k) ≤ y) := by omega
      have h2 : y < 2 ^ (i + 1 + k) * 2 := by omega
      simp [hy, h1, h2]
    · have hge : 2 ^ (i + 1 + k) ≤ y := by omega
      have htb : y.testBit i = (y - 2 ^ (i + 1 + k)).testBit i := by
        have h5 := Nat.testBit_two_pow_add_gt hlt (y - 2 ^ (i + 1 + k))
        rw [Nat.add_sub_of_le hge] at h5
        exact h5
      rw [htb]
      by_cases h3 : y < 2 ^ (i + 1 + k) * 2
      · have h4 : y - 2 ^ (i + 1 + k) < 2 ^ (i + 1 + k) := by omega
        simp [hy, hge, h3, h4]
      · have h4 : ¬ (y - 2 ^ (i + 1 + k) < 2 ^ (i + 1 + k)) := by omega
        simp [hy, hge, h3, h4]

/-- Adding 2^i to a number whose bit i is 0 changes no other bit. -/
theorem tb_add_pow (z i j : Nat) (h : z.testBit i = false) (hj : j ≠ i) :
    (z + 2 ^ i).testBit j = z.testBit j := by
  have hpos : 0 < 2 ^ (i + 1) := Nat.two_pow_pos (i + 1)
  have h2 : 2 ^ (i + 1) = 2 ^ i * 2 := Nat.pow_succ 2 i
  have hr : z % 2 ^ (i + 1) < 2 ^ (i + 1) := Nat.mod_lt _ hpos
  have hri : (z % 2 ^ (i + 1)).testBit i = false := by
    rw [Nat.testBit_mod_two_pow]; simp [h]
  have hr2 : z % 2 ^ (i + 1) < 2 ^ i := by
    rcases Nat.lt_or_ge (z % 2 ^ (i + 1)) (2 ^ i) with hl | hle
    · exact hl
    · have h6 := Nat.testBit_of_two_pow_le_and_two_pow_add_one_gt hle hr
      rw [hri] at h6
      exact absurd h6 (by decide)
  have hdm := Nat.div_add_mod z (2 ^ (i + 1))
  have hlt : 2 ^ i + z % 2 ^ (i + 1) < 2 ^ (i + 1) := by omega
  have hz2 : z + 2 ^ i = 2 ^ (i + 1) * (z / 2 ^ (i + 1)) + (2 ^ i + z % 2 ^ (i + 1)) := by
    generalize 2 ^ (i + 1) * (z / 2 ^ (i + 1)) = A at hdm ⊢
    generalize z % 2 ^ (i + 1) = C at hdm ⊢
    omega
  have hz : z.testBit j = (2 ^ (i + 1) * (z / 2 ^ (i + 1)) + z % 2 ^ (i + 1)).testBit j := by
    rw [hdm]
  rw [hz2, hz, Nat.testBit_two_pow_mul_add _ hlt, Nat.testBit_two_pow_mul_add _ hr]
  by_cases hji : j < i + 1
  · have hji' : j < i := by omega
    simp only [hji, ite_true]
    exact Nat.testBit_two_pow_add_gt hji' _
  · simp only [hji, ite_false]

theorem fl_sound (n i D y : Nat) (h : (fl n i D).testBit y = true) :
    ∃ y', D.testBit y' = true ∧ ∀ j, j ≠ i → y'.testBit j = y.testBit j := by
  unfold fl at h
  simp only [Nat.testBit_or, Nat.testBit_shiftLeft, Nat.testBit_and, Nat.testBit_shiftRight, mk_spec] at h
  simp at h
  rcases h with ⟨hge, hD, _, hb⟩ | ⟨hD, _, hb⟩
  · refine ⟨y - 2 ^ i, hD, fun j hj => ?_⟩
    have h7 := tb_add_pow (y - 2 ^ i) i j hb hj
    rw [Nat.sub_add_cancel hge] at h7
    exact h7.symm
  · refine ⟨2 ^ i + y, hD, fun j hj => ?_⟩
    rw [Nat.add_comm]
    exact tb_add_pow y i j hb hj

theorem dst_self (y : Nat) : ∀ n, dst y y n = 0 := by
  intro n
  induction n with
  | zero => rfl
  | succ n ih => simp [dst, ih]

theorem dst_flip (y y' c i : Nat) (hag : ∀ j, j ≠ i → y'.testBit j = y.testBit j) :
    ∀ n, dst y c n ≤ dst y' c n + 1 ∧ (n ≤ i → dst y c n = dst y' c n) := by
  intro n
  induction n with
  | zero => simp [dst]
  | succ n ih =>
    obtain ⟨ih1, ih2⟩ := ih
    simp only [dst]
    by_cases hn : n = i
    · have e := ih2 (by omega)
      refine ⟨?_, fun h => by omega⟩
      split <;> split <;> omega
    · have e := hag n hn
      rw [e]
      generalize (if y.testBit n = c.testBit n then 0 else 1) = t
      refine ⟨by omega, fun h => ?_⟩
      have := ih2 (by omega)
      omega

theorem rdAux_sound (n D y : Nat) : ∀ m, (rdAux n D m).testBit y = true →
    D.testBit y = true ∨ ∃ i y', D.testBit y' = true ∧ ∀ j, j ≠ i → y'.testBit j = y.testBit j := by
  intro m
  induction m with
  | zero => intro h; exact Or.inl h
  | succ m ih =>
    intro h
    have e : rdAux n D (m + 1) = rdAux n D m ||| fl n m D := rfl
    rw [e, Nat.testBit_or, Bool.or_eq_true] at h
    rcases h with h | h
    · exact ih h
    · obtain ⟨y', h1, h2⟩ := fl_sound n m D y h
      exact Or.inr ⟨m, y', h1, h2⟩

theorem dil_sound (n D : Nat) : ∀ k y, (dil n D k).testBit y = true →
    ∃ c, D.testBit c = true ∧ dst y c n ≤ k := by
  intro k
  induction k with
  | zero => intro y h; exact ⟨y, h, by rw [dst_self]; exact Nat.le_refl 0⟩
  | succ k ih =>
    intro y h
    have e : dil n D (k + 1) = rdAux n (dil n D k) n := rfl
    rw [e] at h
    rcases rdAux_sound n (dil n D k) y n h with h1 | ⟨i, y', h1, h2⟩
    · obtain ⟨c, hc, hd⟩ := ih y h1
      exact ⟨c, hc, by omega⟩
    · obtain ⟨c, hc, hd⟩ := ih y' h1
      have h3 := (dst_flip y y' c i h2 n).1
      exact ⟨c, hc, by omega⟩

theorem cm_sound (l : List Nat) (y : Nat) (h : (cm l).testBit y = true) : y ∈ l := by
  induction l with
  | nil =>
    have e : cm [] = 0 := rfl
    rw [e] at h
    simp at h
  | cons c t ih =>
    have e : cm (c :: t) = 2 ^ c ||| cm t := rfl
    rw [e, Nat.testBit_or, Nat.testBit_two_pow] at h
    simp only [Bool.or_eq_true, decide_eq_true_eq] at h
    rcases h with h | h
    · subst h
      exact List.mem_cons.2 (Or.inl rfl)
    · exact List.mem_cons.2 (Or.inr (ih h))

/-- Main soundness theorem. -/
theorem cover_of_check (n R : Nat) (code : List Nat) (h : check n R code = true) :
    ∀ y, y < 2 ^ n → ∃ c, c ∈ code ∧ dst y c n ≤ R := by
  intro y hy
  unfold check at h
  have e := Nat.eq_of_beq_eq_true h
  have hb : (dil n (cm code) R).testBit y = true := by
    have h8 := congrArg (fun z => Nat.testBit z y) e
    simp only [Nat.testBit_and, Nat.testBit_two_pow_sub_one] at h8
    simp [hy] at h8
    exact h8
  obtain ⟨c, hc, hd⟩ := dil_sound n (cm code) R y hb
  exact ⟨c, cm_sound code c hc, hd⟩

-- Sanity: the repetition code {000,111} has radius 1 and not radius 0.
theorem rep3_r1 : check 3 1 [0, 7] = true := by decide +kernel
theorem rep3_r0 : check 3 0 [0, 7] = false := by decide +kernel
-- Hamming [7,4] code has radius 1 (16 words), and with one word removed it does not.
theorem ham7 : check 7 1 [0, 15, 51, 60, 85, 90, 102, 105, 22, 25, 37, 42, 67, 76, 112, 127] = true := by decide +kernel
theorem ham7_minus : check 7 1 [15, 51, 60, 85, 90, 102, 105, 22, 25, 37, 42, 67, 76, 112, 127] = false := by decide +kernel

end CovCode
