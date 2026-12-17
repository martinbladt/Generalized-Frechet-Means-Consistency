module

public import PHI1ACFree.Native.ChoiceFreeCutRing
public import PHI1ACFree.Native.ChoiceFreeFiniteMeasure
public import PHI1ACFree.Native.ChoiceFreeScaleBalance
@[expose] public section

/-! # Constructive reciprocal-square bounds for summable event masses -/

namespace PhiMeans.ChoiceFree

local notation "Q" => ConstructiveRational

private theorem rational_one_pos : 0 < (1 : Q) :=
  ConstructiveRational.zero_lt_fraction_one

private theorem rational_natCast_mono : Monotone (fun n : ℕ => (n : Q)) := by
  intro m n h
  induction h with
  | refl => exact le_rfl
  | @step k _ ih =>
    apply ih.trans
    change (k : Q) ≤ (k.succ : Q)
    rw [Nat.cast_succ]
    exact le_add_of_nonneg_right rational_one_pos.le

private theorem one_le_natCast_succ (n : ℕ) : (1 : Q) ≤ (n + 1 : ℕ) := by
  rw [Nat.cast_succ]
  have h : (0 : Q) ≤ (n : Q) := by
    simpa only [Nat.cast_zero] using rational_natCast_mono (Nat.zero_le n)
  simpa only [_root_.zero_add] using _root_.add_le_add h (le_refl (1 : Q))

private theorem natCast_succ_pos (n : ℕ) : (0 : Q) < (n + 1 : ℕ) :=
  rational_one_pos.trans_le (one_le_natCast_succ n)

private theorem q_mul_le_right {a b c : Q} (h : a ≤ b) (hc : 0 ≤ c) : a * c ≤ b * c := by
  by_cases hz : c = 0
  · rw [hz, mul_zero, mul_zero]
  by_cases he : a = b
  · rw [he]
  have hc' : 0 < c := lt_of_not_ge fun h' => hz (le_antisymm h' hc)
  have h' : a < b := lt_of_not_ge fun h' => he (le_antisymm h h')
  exact (mul_lt_mul_of_pos_right h' hc').le

private theorem q_mul_le_left {a b c : Q} (h : a ≤ b) (hc : 0 ≤ c) : c * a ≤ c * b := by
  rw [mul_comm c a, mul_comm c b]
  exact q_mul_le_right h hc

private theorem fieldInverse_mul_self {b : Q} (hb : b ≠ 0) : fieldInverse b * b = 1 := by
  simpa only [fieldRatio, one_mul] using fieldRatio_mul_cancel (1 : Q) b hb

private theorem cancel_mul_right {a b c : Q} (hc : c ≠ 0) (h : a * c = b * c) : a = b := by
  have hh := congrArg (fun x : Q => fieldInverse c * x) h
  have he (x : Q) : fieldInverse c * (x * c) = x := by
    rw [mul_comm x c, ← mul_assoc, fieldInverse_mul_self hc, one_mul]
  simpa only [he] using hh

/-- The reciprocal of the positive integer `n+1` in the constructive rational field. -/
def natReciprocal (n : ℕ) : Q := fieldInverse (((n + 1 : ℕ) : Q))

theorem natReciprocal_pos (n : ℕ) : 0 < natReciprocal n := by
  simpa only [fieldRatio, one_mul, natReciprocal] using
    fieldRatio_pos rational_one_pos (natCast_succ_pos n)

theorem natReciprocal_mul_cast (n : ℕ) : natReciprocal n * ((n + 1 : ℕ) : Q) = 1 :=
  fieldInverse_mul_self (natCast_succ_pos n).ne'

theorem natReciprocal_sq_eq_fieldInverse_square (n : ℕ) :
    natReciprocal n ^ 2 = fieldInverse ((((n + 1 : ℕ) : Q)) ^ 2) := by
  have hpos : 0 < (((n + 1 : ℕ) : Q)) ^ 2 := by
    rw [pow_two]
    exact mul_pos (natCast_succ_pos n) (natCast_succ_pos n)
  have hne := hpos.ne'
  apply cancel_mul_right hne
  rw [fieldInverse_mul_self hne, ← mul_pow, natReciprocal_mul_cast, one_pow]

/-- Every fixed multiple of the reciprocal tolerances eventually lies below any
positive rational tolerance. The witness comes from the constructive Archimedean axiom. -/
theorem exists_mul_natReciprocal_lt (C : Q) {ε : Q} (hε : 0 < ε) :
    ∃ N : ℕ, ∀ n ≥ N, C * natReciprocal n < ε := by
  obtain ⟨N, hN⟩ := exists_lt_nsmul rational_one_pos (fieldRatio C ε)
  rw [nsmul_one] at hN
  refine ⟨N, fun n hn => ?_⟩
  have hlt : fieldRatio C ε < ((n + 1 : ℕ) : Q) :=
    hN.trans_le (rational_natCast_mono (Nat.le_succ_of_le hn))
  have h := mul_lt_mul_of_pos_right hlt hε
  rw [fieldRatio_mul_cancel C ε hε.ne'] at h
  have hh := mul_lt_mul_of_pos_right h (natReciprocal_pos n)
  rwa [mul_right_comm _ ε (natReciprocal n),
    mul_comm ((n + 1 : ℕ) : Q) (natReciprocal n), natReciprocal_mul_cast, one_mul] at hh

/-- Reciprocal tolerances converge to zero in the cut completion. -/
theorem natReciprocal_baseConvergesTo_zero :
    BracketedReal.BaseConvergesTo natReciprocal (0 : CutReal) := by
  intro ε hε
  obtain ⟨N, hN⟩ := exists_mul_natReciprocal_lt 1 hε
  refine ⟨N, fun n hn => ⟨?_, ?_⟩⟩
  · have hle : natReciprocal n ≤ ε := by simpa only [one_mul] using (hN n hn).le
    exact BracketedReal.ofBase_le_iff.mpr (sub_nonpos.mpr hle)
  · exact BracketedReal.ofBase_le_iff.mpr (_root_.add_nonneg (natReciprocal_pos n).le hε.le)

private theorem natReciprocal_le_one (n : ℕ) : natReciprocal n ≤ 1 := by
  have h := q_mul_le_left (one_le_natCast_succ n) (natReciprocal_pos n).le
  rwa [mul_one, natReciprocal_mul_cast] at h

theorem natReciprocal_succ_sub (n : ℕ) :
    natReciprocal n - natReciprocal (n + 1) = natReciprocal n * natReciprocal (n + 1) := by
  have hne : (((n + 1 + 1 : ℕ) : Q)) ≠ 0 := (natCast_succ_pos (n + 1)).ne'
  apply cancel_mul_right hne
  have h : natReciprocal n * ((n + 1 + 1 : ℕ) : Q) = 1 + natReciprocal n := by
    rw [Nat.cast_succ, mul_add, natReciprocal_mul_cast, mul_one]
  rw [sub_mul, h, natReciprocal_mul_cast, add_comm (1 : Q), add_sub_cancel_right,
    mul_assoc, natReciprocal_mul_cast, mul_one]

/-- A reciprocal square is bounded by the difference of two successive
reciprocals, with a factor of two to include the first term. -/
theorem natReciprocal_square_le_step (n : ℕ) :
    natReciprocal n ^ 2 ≤ (1 + 1 : Q) * (natReciprocal n - natReciprocal (n + 1)) := by
  have h : natReciprocal n * ((n + 1 + 1 : ℕ) : Q) ≤ 1 + 1 := by
    rw [Nat.cast_succ, mul_add, natReciprocal_mul_cast, mul_one]
    exact _root_.add_le_add (le_refl _) (natReciprocal_le_one n)
  have h' := q_mul_le_right h (natReciprocal_pos (n + 1)).le
  rw [mul_assoc, mul_comm ((n + 1 + 1 : ℕ) : Q) (natReciprocal (n + 1)),
    natReciprocal_mul_cast, mul_one] at h'
  calc
    natReciprocal n ^ 2 = natReciprocal n * natReciprocal n := pow_two _
    _ ≤ natReciprocal n * ((1 + 1) * natReciprocal (n + 1)) :=
      q_mul_le_left h' (natReciprocal_pos n).le
    _ = _ := by
      rw [natReciprocal_succ_sub, ← mul_assoc, mul_comm (natReciprocal n) (1 + 1), mul_assoc]

/-- The finite reciprocal-square tail bound retaining the last telescoping term. -/
theorem partialSum_shift_reciprocalSquare_le_sub (C : Q) (hC : 0 ≤ C) (N n : ℕ) :
    partialSum (fun k => C * natReciprocal (N + k) ^ 2) n ≤
      (C + C) * (natReciprocal N - natReciprocal (N + n)) := by
  induction n with
  | zero => simp only [partialSum, Nat.add_zero, sub_self, mul_zero, le_refl]
  | succ n ih =>
    have hstep : C * natReciprocal (N + n) ^ 2 ≤
        (C + C) * (natReciprocal (N + n) - natReciprocal (N + n + 1)) := by
      have h := q_mul_le_left (natReciprocal_square_le_step (N + n)) hC
      rwa [← mul_assoc, mul_add C, mul_one] at h
    calc
      _ = partialSum (fun k => C * natReciprocal (N + k) ^ 2) n +
          C * natReciprocal (N + n) ^ 2 := rfl
      _ ≤ (C + C) * (natReciprocal N - natReciprocal (N + n)) +
          (C + C) * (natReciprocal (N + n) - natReciprocal (N + n + 1)) :=
        _root_.add_le_add ih hstep
      _ = _ := by rw [← mul_add, sub_add_sub_cancel, Nat.add_assoc N n 1]

/-- Every finite reciprocal-square tail starting at `N` is bounded by
`(C+C)/(N+1)`, independently of the number of terms in that tail. -/
theorem partialSum_shift_reciprocalSquare_le (C : Q) (hC : 0 ≤ C) (N n : ℕ) :
    partialSum (fun k => C * natReciprocal (N + k) ^ 2) n ≤ (C + C) * natReciprocal N :=
  (partialSum_shift_reciprocalSquare_le_sub C hC N n).trans
    (q_mul_le_left (sub_le_self _ (natReciprocal_pos (N + n)).le) (_root_.add_nonneg hC hC))

/-- The epsilon-tail certificate for the cut-valued first Borel–Cantelli theorem,
when the individual masses have a reciprocal-square bound. -/
theorem exists_small_cut_partialSum_of_reciprocalSquare_bound
    (C : Q) (hC : 0 ≤ C) (a : ℕ → CutReal)
    (ha : ∀ n, a n ≤ BracketedReal.ofBase (C * natReciprocal n ^ 2))
    (ε : Q) (hε : 0 < ε) :
    ∃ N : ℕ, ∀ n : ℕ, partialSum (fun k => a (N + k)) n ≤ BracketedReal.ofBase ε := by
  obtain ⟨N, hN⟩ := exists_mul_natReciprocal_lt (C + C) hε
  refine ⟨N, fun n => ?_⟩
  have hcmp : partialSum (fun k => a (N + k)) n ≤
      BracketedReal.ofBase (partialSum (fun k => C * natReciprocal (N + k) ^ 2) n) := by
    induction n with
    | zero => exact le_refl (0 : CutReal)
    | succ n ih =>
      simp only [partialSum, BracketedReal.ofBase_add]
      exact BracketedReal.add_le_add ih (ha (N + n))
  exact hcmp.trans (BracketedReal.ofBase_le_iff.mpr
    ((partialSum_shift_reciprocalSquare_le C hC N n).trans (hN N le_rfl).le))

end PhiMeans.ChoiceFree
