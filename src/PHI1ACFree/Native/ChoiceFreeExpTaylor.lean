module

public import PHI1ACFree.Native.ChoiceFreeSummableBounds
public import Mathlib.Algebra.Order.Ring.Abs
public import Mathlib.Data.Nat.Factorial.Basic

@[expose] public section

/-! # Constructive Cauchy bounds for rational exponential Taylor sums -/

namespace PhiMeans.ChoiceFree

local notation "Q" => ConstructiveRational

-- Use the explicit scalar order to avoid ordered-ring fallback instances.
private local instance (priority := 2000) orderedRationalRing : IsOrderedRing Q where
  toIsOrderedAddMonoid := ConstructiveRational.instIsOrderedAddMonoid
  zero_le_one := ConstructiveRational.zero_lt_fraction_one.le
  mul_le_mul_of_nonneg_left a ha b c hbc := by
    by_cases hz : a = 0
    · rw [hz, zero_mul, zero_mul]
    by_cases he : b = c
    · rw [he]
    have ha' : 0 < a := lt_of_not_ge fun h => hz (le_antisymm h ha)
    have hbc' : b < c := lt_of_not_ge fun h => he (le_antisymm hbc h)
    exact (mul_lt_mul_of_pos_left hbc' ha').le
  mul_le_mul_of_nonneg_right a ha b c hbc := by
    by_cases hz : a = 0
    · rw [hz, mul_zero, mul_zero]
    by_cases he : b = c
    · rw [he]
    have ha' : 0 < a := lt_of_not_ge fun h => hz (le_antisymm h ha)
    have hbc' : b < c := lt_of_not_ge fun h => he (le_antisymm hbc h)
    exact (mul_lt_mul_of_pos_right hbc' ha').le

private local instance (priority := 2000) rationalAddLeftReflectLE : AddLeftReflectLE Q where
  le_of_add_le_add_left {a _ _} h := by
    have h' := IsOrderedAddMonoid.add_le_add_right _ _ h (-a)
    simpa only [← _root_.add_assoc, neg_add_cancel, _root_.zero_add] using h'

private local instance (priority := 2000) rationalAddRightReflectLE : AddRightReflectLE Q where
  le_of_add_le_add_right {b _ _} h := by
    have h' := IsOrderedAddMonoid.add_le_add_left _ _ h (-b)
    simpa only [_root_.add_assoc, add_neg_cancel, _root_.add_zero] using h'

private theorem qOnePos : 0 < (1 : Q) :=
  ConstructiveRational.zero_lt_fraction_one

private theorem qCastMono : Monotone (fun k : ℕ => (k : Q)) := by
  intro m n h
  induction h with
  | refl => exact le_rfl
  | @step k _ ih =>
    apply ih.trans
    change (k : Q) ≤ (k.succ : Q)
    rw [Nat.cast_succ]
    exact le_add_of_nonneg_right qOnePos.le

private theorem qCastNonneg (n : ℕ) : (0 : Q) ≤ n := by
  simpa only [Nat.cast_zero] using qCastMono (Nat.zero_le n)

private def qHalf : Q := fieldInverse (1 + 1)

private theorem qHalf_pos : 0 < qHalf := by
  simpa only [qHalf, fieldRatio, one_mul] using fieldRatio_pos qOnePos (add_pos qOnePos qOnePos)

private theorem qHalf_add_qHalf : qHalf + qHalf = 1 := by
  have he := fieldRatio_mul_cancel (1 : Q) (1 + 1) (add_pos qOnePos qOnePos).ne'
  simpa only [fieldRatio, one_mul, mul_add, mul_one, qHalf] using he

private theorem mul_qHalf_le_of_add_self_le {a b : Q} (h : a + a ≤ b) :
    a ≤ b * qHalf := by
  have h' := mul_le_mul_of_nonneg_right h qHalf_pos.le
  rwa [add_mul, ← mul_add, qHalf_add_qHalf, mul_one] at h'

private theorem qHalf_mul_natReciprocal_le_succ (n : ℕ) :
    qHalf * natReciprocal n ≤ natReciprocal (n + 1) := by
  let a : Q := ((n + 1 : ℕ) : Q)
  let b : Q := ((n + 1 + 1 : ℕ) : Q)
  have ha : 1 ≤ a := by
    change (1 : Q) ≤ ((n + 1 : ℕ) : Q)
    rw [Nat.cast_succ]
    simpa only [_root_.zero_add] using add_le_add (qCastNonneg n) (le_refl (1 : Q))
  have hb : b ≤ a + a := by
    change ((n + 1 + 1 : ℕ) : Q) ≤ a + a
    rw [Nat.cast_succ]
    exact add_le_add le_rfl ha
  have hbh : b * qHalf ≤ a := by
    have hh := mul_le_mul_of_nonneg_right hb qHalf_pos.le
    rwa [add_mul, ← mul_add, qHalf_add_qHalf, mul_one] at hh
  have hm := mul_le_mul_of_nonneg_right hbh (natReciprocal_pos (n + 1)).le
  have hbInv : b * natReciprocal (n + 1) = 1 :=
    (mul_comm _ _).trans (natReciprocal_mul_cast (n + 1))
  have haInv : a * natReciprocal n = 1 :=
    (mul_comm _ _).trans (natReciprocal_mul_cast n)
  rw [mul_right_comm b, hbInv, one_mul] at hm
  have hm' := mul_le_mul_of_nonneg_right hm (natReciprocal_pos n).le
  rwa [mul_right_comm a, haInv, one_mul] at hm'

/-- The exponential Taylor terms, using the recurrence
`t₀ = 1` and `tₙ₊₁ = tₙ x/(n+1)`. -/
def expTaylorTerm (x : Q) : ℕ → Q
  | 0 => 1
  | n + 1 => expTaylorTerm x n * x * natReciprocal n

private theorem fieldInverse_mul_self {b : Q} (hb : b ≠ 0) : fieldInverse b * b = 1 := by
  simpa only [fieldRatio, one_mul] using fieldRatio_mul_cancel (1 : Q) b hb

private theorem fieldInverse_mul_of_pos {a b : Q} (ha : 0 < a) (hb : 0 < b) :
    fieldInverse (a * b) = fieldInverse a * fieldInverse b := by
  have hL := fieldInverse_mul_self (mul_pos ha hb).ne'
  have hR : (fieldInverse a * fieldInverse b) * (a * b) = 1 := by
    rw [mul_mul_mul_comm, fieldInverse_mul_self ha.ne', fieldInverse_mul_self hb.ne', one_mul]
  have h := congrArg (fun z : Q => z * fieldInverse (a * b)) (hL.trans hR.symm)
  have hc : (a * b) * fieldInverse (a * b) = 1 := (mul_comm _ _).trans hL
  simpa only [mul_assoc, hc, mul_one] using h

/-- The recursive terms are exactly the terms `x^n/n!` of the exponential series. -/
theorem expTaylorTerm_eq_pow_fieldInverse_factorial (x : Q) (n : ℕ) :
    expTaylorTerm x n = x ^ n * fieldInverse (Nat.factorial n : Q) := by
  induction n with
  | zero =>
    rw [expTaylorTerm, pow_zero, Nat.factorial_zero, Nat.cast_one, one_mul]
    simpa only [mul_one] using (fieldInverse_mul_self qOnePos.ne').symm
  | succ n ih =>
    have hn : (0 : Q) < (n + 1 : ℕ) := by
      rw [Nat.cast_succ]
      exact add_pos_of_nonneg_of_pos (qCastNonneg n) qOnePos
    have hf : (0 : Q) < (Nat.factorial n : Q) := by
      have h := qCastMono (Nat.factorial_pos n)
      exact qOnePos.trans_le (by simpa only [Nat.cast_one] using h)
    rw [expTaylorTerm, ih, pow_succ, Nat.factorial_succ, Nat.cast_mul,
      fieldInverse_mul_of_pos hn hf]
    unfold natReciprocal
    ac_rfl

/-- The sum of the Taylor terms with indices strictly below `n`. -/
def expTaylorPartialSum (x : Q) (n : ℕ) : Q :=
  partialSum (expTaylorTerm x) n

theorem abs_expTaylorTerm_succ_le_half (x : Q) (n : ℕ)
    (h : |x| + |x| ≤ ((n + 1 : ℕ) : Q)) :
    |expTaylorTerm x (n + 1)| ≤ |expTaylorTerm x n| * fieldInverse (1 + 1) := by
  have h' := mul_le_mul_of_nonneg_right (mul_qHalf_le_of_add_self_le h) (natReciprocal_pos n).le
  have hinv := natReciprocal_mul_cast n
  rw [mul_right_comm ((n + 1 : ℕ) : Q), mul_comm ((n + 1 : ℕ) : Q) (natReciprocal n),
    hinv, one_mul] at h'
  rw [expTaylorTerm, abs_mul, abs_mul, abs_of_nonneg (natReciprocal_pos n).le, mul_assoc]
  exact mul_le_mul_of_nonneg_left h' (abs_nonneg _)

private theorem abs_expTaylorTerm_shift_le_reciprocal (x : Q) {K : ℕ}
    (hK : |x| + |x| ≤ ((K + 1 : ℕ) : Q)) (j : ℕ) :
    |expTaylorTerm x (K + j)| ≤ |expTaylorTerm x K| * natReciprocal j := by
  induction j with
  | zero =>
    have h0 := natReciprocal_mul_cast 0
    change natReciprocal 0 * 1 = 1 at h0
    rw [mul_one] at h0
    rw [Nat.add_zero, h0, mul_one]
  | succ j ih =>
    have he : |x| + |x| ≤ ((K + j + 1 : ℕ) : Q) :=
      hK.trans (qCastMono (Nat.succ_le_succ (Nat.le_add_right K j)))
    rw [Nat.add_succ]
    calc
      _ ≤ |expTaylorTerm x (K + j)| * qHalf := abs_expTaylorTerm_succ_le_half x _ he
      _ ≤ (|expTaylorTerm x K| * natReciprocal j) * qHalf :=
        mul_le_mul_of_nonneg_right ih qHalf_pos.le
      _ = |expTaylorTerm x K| * (qHalf * natReciprocal j) := by
        rw [mul_assoc, mul_comm (natReciprocal j) qHalf]
      _ ≤ _ := mul_le_mul_of_nonneg_left (qHalf_mul_natReciprocal_le_succ j) (abs_nonneg _)

private theorem term_le_twice_decay (x : Q) (k : ℕ)
    (hk : |x| + |x| ≤ ((k + 1 : ℕ) : Q)) :
    |expTaylorTerm x k| ≤ (1 + 1) * (|expTaylorTerm x k| - |expTaylorTerm x (k + 1)|) := by
  have h := mul_le_mul_of_nonneg_left (abs_expTaylorTerm_succ_le_half x k hk)
    (add_nonneg qOnePos.le qOnePos.le)
  have hR : (1 + 1 : Q) * (|expTaylorTerm x k| * qHalf) = |expTaylorTerm x k| := by
    rw [mul_comm (1 + 1), mul_assoc, mul_comm qHalf, add_mul, one_mul, qHalf_add_qHalf, mul_one]
  change (1 + 1) * |expTaylorTerm x (k + 1)| ≤
    (1 + 1) * (|expTaylorTerm x k| * qHalf) at h
  rw [hR] at h
  calc
    |expTaylorTerm x k| = (1 + 1) * |expTaylorTerm x k| - |expTaylorTerm x k| := by
      rw [add_mul, one_mul, add_sub_cancel_right]
    _ ≤ (1 + 1) * |expTaylorTerm x k| - (1 + 1) * |expTaylorTerm x (k + 1)| :=
      sub_le_sub le_rfl h
    _ = _ := (mul_sub _ _ _).symm

/-- An explicit finite-tail bound. Beyond a cutoff with `2|x| ≤ N+1`,
the absolute sum of any finite Taylor tail is at most twice its first term's magnitude. -/
theorem abs_expTaylor_tail_le (x : Q) {N : ℕ}
    (hN : |x| + |x| ≤ ((N + 1 : ℕ) : Q)) (m : ℕ) :
    |partialSum (fun j => expTaylorTerm x (N + j)) m| ≤
      (1 + 1) * |expTaylorTerm x N| := by
  have htel (k : ℕ) : |partialSum (fun j => expTaylorTerm x (N + j)) k| ≤
      (1 + 1) * (|expTaylorTerm x N| - |expTaylorTerm x (N + k)|) := by
    induction k with
    | zero => simp only [partialSum, Nat.add_zero, abs_zero, sub_self, mul_zero, le_refl]
    | succ k ih =>
      have hk := hN.trans (qCastMono (Nat.succ_le_succ (Nat.le_add_right N k)))
      calc
        _ = |partialSum (fun j => expTaylorTerm x (N + j)) k + expTaylorTerm x (N + k)| := rfl
        _ ≤ |partialSum (fun j => expTaylorTerm x (N + j)) k| +
            |expTaylorTerm x (N + k)| := abs_add_le _ _
        _ ≤ (1 + 1) * (|expTaylorTerm x N| - |expTaylorTerm x (N + k)|) +
            (1 + 1) * (|expTaylorTerm x (N + k)| - |expTaylorTerm x (N + k + 1)|) :=
          add_le_add ih (term_le_twice_decay x (N + k) hk)
        _ = _ := by rw [← mul_add, sub_add_sub_cancel, Nat.add_assoc N k 1]
  exact (htel m).trans (mul_le_mul_of_nonneg_left (sub_le_self _ (abs_nonneg _))
    (add_nonneg qOnePos.le qOnePos.le))

private theorem partialSum_add_tail (f : ℕ → Q) (N m : ℕ) :
    partialSum f (N + m) = partialSum f N + partialSum (fun j => f (N + j)) m := by
  induction m with
  | zero => simp only [partialSum, add_zero]
  | succ m ih => rw [Nat.add_succ, partialSum, partialSum, ih, add_assoc]

/-- At each constructive rational input, the exponential Taylor partial sums
form a Cauchy sequence, with the finite-tail bound above. -/
theorem isBaseCauchy_expTaylorPartialSum (x : Q) :
    BracketedReal.IsBaseCauchy (expTaylorPartialSum x) := by
  obtain ⟨K, hK⟩ := exists_lt_nsmul qOnePos (|x| + |x|)
  rw [nsmul_one] at hK
  have hK' : |x| + |x| ≤ ((K + 1 : ℕ) : Q) := hK.le.trans (qCastMono (Nat.le_succ K))
  intro ε hε
  obtain ⟨j, hj⟩ := exists_mul_natReciprocal_lt ((1 + 1) * |expTaylorTerm x K|) hε
  have ht (r s : ℕ) (hr : K + j ≤ r) (hrs : r ≤ s) :
      |expTaylorPartialSum x s - expTaylorPartialSum x r| < ε := by
    obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le ((Nat.le_add_right K j).trans hr)
    obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hrs
    have hjk : j ≤ k := Nat.le_of_add_le_add_left hr
    have hbound := hK'.trans (qCastMono (Nat.succ_le_succ (Nat.le_add_right K k)))
    change |partialSum (expTaylorTerm x) (K + k + d) - partialSum (expTaylorTerm x) (K + k)| < ε
    rw [partialSum_add_tail (expTaylorTerm x) (K + k) d, add_comm, add_sub_cancel_right]
    calc
      _ ≤ (1 + 1) * |expTaylorTerm x (K + k)| := abs_expTaylor_tail_le x hbound d
      _ ≤ (1 + 1) * (|expTaylorTerm x K| * natReciprocal k) :=
        mul_le_mul_of_nonneg_left (abs_expTaylorTerm_shift_le_reciprocal x hK' k)
          (add_nonneg qOnePos.le qOnePos.le)
      _ < ε := by
        rw [← mul_assoc]
        exact hj k hjk
  refine ⟨K + j, fun m hm n hn => ?_⟩
  apply sub_lt_iff_lt_add'.mp
  rcases le_total n m with h | h
  · exact (le_abs_self _).trans_lt (ht n m hn h)
  · have hh := ht m n hm h
    rw [abs_sub_comm] at hh
    exact (le_abs_self _).trans_lt hh

/-- The bracketed-cut limit of the rational exponential Taylor sums. -/
def expTaylorLimit (x : Q) : CutReal :=
  BracketedReal.limitOfBaseCauchy _ (isBaseCauchy_expTaylorPartialSum x)

theorem baseConvergesTo_expTaylorLimit (x : Q) :
    BracketedReal.BaseConvergesTo (expTaylorPartialSum x) (expTaylorLimit x) :=
  BracketedReal.limitOfBaseCauchy_converges _

end PhiMeans.ChoiceFree
