module

public import PHI1ACFree.Native.ChoiceFreeExpTaylorAddition

@[expose] public section

/-! # Sine and cosine on the constructive cut reals

The paired Taylor recurrence rotates each subsequent coefficient. On a
bounded cut interval, both coordinate series have the same rational
exponential majorant, which gives their Cauchy limits directly.
-/

namespace PhiMeans.ChoiceFree

open BracketedReal

local notation "Q" => ConstructiveRational

attribute [local instance 2000] BracketedReal.orderedRingOfStrictLinearOrder

private local instance (priority := 2000) : NoMaxOrder Q :=
  ⟨fun a => ⟨a + 1, lt_add_of_pos_right a ConstructiveRational.zero_lt_fraction_one⟩⟩

private local instance (priority := 2000) : IsOrderedAddMonoid Q :=
  ConstructiveRational.instIsOrderedAddMonoid

private local instance (priority := 2000) rationalAddRightReflectLE : AddRightReflectLE Q where
  le_of_add_le_add_right {b _ _} h := by
    have h' := IsOrderedAddMonoid.add_le_add_left _ _ h (-b)
    simpa only [_root_.add_assoc, add_neg_cancel, _root_.add_zero] using h'

private theorem qOnePos : 0 < (1 : Q) :=
  ConstructiveRational.zero_lt_fraction_one

/-- The Taylor term of order n, in cosine and sine coordinates. -/
def cutTrigTaylorTerm (x : CutReal) : ℕ → CutReal × CutReal
  | 0 => (1, 0)
  | n + 1 =>
    let t := cutTrigTaylorTerm x n
    (-t.2 * x * ofBase (natReciprocal n), t.1 * x * ofBase (natReciprocal n))

/-- The scalar monomial x raised to n and divided by n factorial. -/
def cutTaylorMonomial (x : CutReal) (n : ℕ) : CutReal :=
  x ^ n * ofBase (expTaylorTerm 1 n)

theorem cutTaylorMonomial_eq_pow_fact (x : CutReal) (n : ℕ) :
    cutTaylorMonomial x n = x ^ n * ofBase (fieldInverse (Nat.factorial n : Q)) := by
  rw [cutTaylorMonomial, expTaylorTerm_eq_pow_fieldInverse_factorial, one_pow, one_mul]

private theorem cutTaylorMonomial_zero (x : CutReal) : cutTaylorMonomial x 0 = 1 := by
  simp only [cutTaylorMonomial, expTaylorTerm, pow_zero, one_mul]
  rfl

private theorem cutTaylorMonomial_succ (x : CutReal) (n : ℕ) :
    cutTaylorMonomial x (n + 1) = cutTaylorMonomial x n * x * ofBase (natReciprocal n) := by
  simp only [cutTaylorMonomial, expTaylorTerm, mul_one, ofBase_mul, pow_succ]
  ring

/-- The even Taylor terms are the signed cosine monomials. -/
theorem cutTrigTaylorTerm_even (x : CutReal) (n : ℕ) :
    cutTrigTaylorTerm x (2 * n) = ((-1 : CutReal) ^ n * cutTaylorMonomial x (2 * n), 0) := by
  induction n with
  | zero =>
    simp only [Nat.mul_zero, cutTrigTaylorTerm, pow_zero, cutTaylorMonomial_zero, one_mul]
  | succ n ih =>
    rw [show 2 * (n + 1) = 2 * n + 1 + 1 by omega, cutTrigTaylorTerm, cutTrigTaylorTerm, ih]
    simp only [neg_zero, zero_mul, cutTaylorMonomial_succ, pow_succ]
    apply Prod.ext
    · change -((-1 : CutReal) ^ n * cutTaylorMonomial x (2 * n) * x *
        ofBase (natReciprocal (2 * n))) * x * ofBase (natReciprocal (2 * n + 1)) = _
      ring
    · rfl

/-- The odd Taylor terms are the signed sine monomials. -/
theorem cutTrigTaylorTerm_odd (x : CutReal) (n : ℕ) :
    cutTrigTaylorTerm x (2 * n + 1) = (0, (-1 : CutReal) ^ n * cutTaylorMonomial x (2 * n + 1)) := by
  rw [cutTrigTaylorTerm, cutTrigTaylorTerm_even]
  simp only [neg_zero, zero_mul, cutTaylorMonomial_succ]
  apply Prod.ext
  · rfl
  · change (-1 : CutReal) ^ n * cutTaylorMonomial x (2 * n) * x * ofBase (natReciprocal (2 * n)) = _
    ring

private theorem cutAbs_ofBase_le_nonneg {r : Q} (hr : 0 ≤ r) :
    cutAbs (ofBase r) ≤ ofBase r := by
  have hr' : (0 : CutReal) ≤ ofBase r := ofBase_le_iff.mpr hr
  exact (cutAbs_le_iff hr').mpr ⟨le_rfl, (neg_nonpos.mpr hr').trans hr'⟩

/-- A rational bound for the input absolute value bounds both Taylor terms. -/
theorem cutTrigTaylorTerm_le_expTaylorTerm (x : CutReal) {R : Q} (hR : 0 ≤ R)
    (hx : cutAbs x ≤ ofBase R) (n : ℕ) :
    cutAbs (cutTrigTaylorTerm x n).1 ≤ ofBase (expTaylorTerm R n) ∧
      cutAbs (cutTrigTaylorTerm x n).2 ≤ ofBase (expTaylorTerm R n) := by
  induction n with
  | zero =>
    exact ⟨cutAbs_ofBase_le_nonneg qOnePos.le,
      ((cutAbs_eq_zero_iff (0 : CutReal)).mpr rfl).trans_le (ofBase_le_iff.mpr qOnePos.le)⟩
  | succ n ih =>
    have hprod {v : CutReal} (hv : cutAbs v ≤ ofBase (expTaylorTerm R n)) :
        cutAbs (v * x * ofBase (natReciprocal n)) ≤ ofBase (expTaylorTerm R (n + 1)) := calc
      _ ≤ cutAbs (v * x) * cutAbs (ofBase (natReciprocal n)) := cutAbs_mul_le _ _
      _ ≤ (cutAbs v * cutAbs x) * cutAbs (ofBase (natReciprocal n)) :=
        mul_le_mul_of_nonnegative (cutAbs_nonneg _) (cutAbs_nonneg _)
          (cutAbs_mul_le _ _) le_rfl
      _ ≤ (ofBase (expTaylorTerm R n) * ofBase R) * ofBase (natReciprocal n) :=
        mul_le_mul_of_nonnegative
          ((signedMul_eq_mulNonneg (cutAbs_nonneg v) (cutAbs_nonneg x)).symm ▸
            mulNonneg_nonneg _ _ (cutAbs_nonneg v) (cutAbs_nonneg x))
          (cutAbs_nonneg _)
          (mul_le_mul_of_nonnegative (cutAbs_nonneg _) (cutAbs_nonneg _) hv hx)
          (cutAbs_ofBase_le_nonneg (natReciprocal_pos n).le)
      _ = _ := by rw [← ofBase_mul, ← ofBase_mul, expTaylorTerm]
    exact ⟨hprod ((cutAbs_neg _).trans_le ih.2), hprod ih.1⟩

private theorem partialSum_shift {A : Type*} [AddMonoid A] (f : ℕ → A) (n m : ℕ) :
    partialSum f (n + m) = partialSum f n + partialSum (fun j => f (n + j)) m := by
  induction m with
  | zero => simp only [partialSum, _root_.add_zero]
  | succ m ih => rw [Nat.add_succ, partialSum, partialSum, ih, _root_.add_assoc]

private theorem dominated_cut_partialSum (f : ℕ → CutReal) (F : ℕ → Q)
    (h : ∀ i, cutAbs (f i) ≤ ofBase (F i)) (n : ℕ) :
    cutAbs (partialSum f n) ≤ ofBase (partialSum F n) := by
  induction n with
  | zero => exact ((cutAbs_eq_zero_iff (0 : CutReal)).mpr rfl).le
  | succ n ih =>
    exact ((cutAbs_add_le _ _).trans (_root_.add_le_add ih (h n))).trans_eq (ofBase_add _ _).symm

/-- Any cut-valued series dominated termwise by the rational exponential
majorant has a Cauchy cutoff independent of the particular series. -/
theorem cutTaylor_dominated_tail (R : Q) (ε : Q) (hε : 0 < ε) :
    ∃ N : ℕ, ∀ (f : ℕ → CutReal), (∀ i, cutAbs (f i) ≤ ofBase (expTaylorTerm R i)) →
      ∀ m ≥ N, ∀ n ≥ N, cutAbs (partialSum f m - partialSum f n) ≤ ofBase ε := by
  obtain ⟨N, hN⟩ := isBaseCauchy_expTaylorPartialSum R ε hε
  refine ⟨N, fun f hf m hm n hn => ?_⟩
  have hordered (i j : ℕ) (hi : N ≤ i) (hij : i ≤ j) :
      cutAbs (partialSum f j - partialSum f i) ≤ ofBase ε := by
    obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hij
    have hq := hN (i + k) (hi.trans (Nat.le_add_right i k)) i hi
    have hq' := (sub_lt_iff_lt_add').mpr hq
    unfold expTaylorPartialSum at hq'
    rw [partialSum_shift (expTaylorTerm R), _root_.add_comm, add_sub_cancel_right] at hq'
    rw [partialSum_shift f, _root_.add_comm (partialSum f i), add_sub_cancel_right]
    exact (dominated_cut_partialSum _ _ (fun j => hf (i + j)) k).trans
      (ofBase_le_iff.mpr hq'.le)
  rcases Nat.le_total n m with h | h
  · exact hordered n m hn h
  · rw [← cutAbs_neg, neg_sub]
    exact hordered m n hm h

private theorem cutTaylor_dominated_isCauchy (f : ℕ → CutReal) {R : Q}
    (h : ∀ i, cutAbs (f i) ≤ ofBase (expTaylorTerm R i)) : IsCutCauchy (partialSum f) := by
  intro ε hε
  obtain ⟨N, hN⟩ := cutTaylor_dominated_tail R ε hε
  exact ⟨N, fun m hm n hn =>
    ((cutDistanceData_dist_le_iff (ofBase_le_iff.mpr hε.le)).mp (hN f h m hm n hn)).1⟩

/-- The rational exponential majorant also gives a decidable bound
on every finite tail after a specified index. -/
theorem cutTaylor_dominated_tail_at (R : Q) (f : ℕ → CutReal)
    (hf : ∀ i, cutAbs (f i) ≤ ofBase (expTaylorTerm R i)) {N : ℕ}
    (hN : |R|+|R| ≤ ((N+1 : ℕ) : Q)) (m : ℕ) :
    cutAbs (partialSum f (N+m)-partialSum f N) ≤ ofBase ((1+1)*|expTaylorTerm R N|) := by
  rw [partialSum_shift f,_root_.add_comm (partialSum f N),add_sub_cancel_right]
  exact (dominated_cut_partialSum _ _ (fun j => hf (N+j)) m).trans
    (ofBase_le_iff.mpr ((le_abs_self _).trans (abs_expTaylor_tail_le R hN m)))

/-- The cosine Taylor sum of the terms with indices below n. -/
def cutCosTaylorSum (x : CutReal) (n : ℕ) : CutReal :=
  partialSum (fun i => (cutTrigTaylorTerm x i).1) n

/-- The sine Taylor sum of the terms with indices below n. -/
def cutSinTaylorSum (x : CutReal) (n : ℕ) : CutReal :=
  partialSum (fun i => (cutTrigTaylorTerm x i).2) n

theorem trigTaylor_cutTrigTaylorSum_cauchy (x : CutReal) :
    IsCutCauchy (cutCosTaylorSum x) ∧ IsCutCauchy (cutSinTaylorSum x) := by
  obtain ⟨_, U, _, hU, _⟩ := (cutAbs x).bracket qOnePos
  let R := max (1 : Q) U
  have hR : 0 ≤ R := qOnePos.le.trans (le_max_left _ _)
  have hx : cutAbs x ≤ ofBase R := (le_ofBase_of_not_lower hU).trans
    (ofBase_le_iff.mpr (le_max_right _ _))
  have h (n : ℕ) := cutTrigTaylorTerm_le_expTaylorTerm x hR hx n
  exact ⟨cutTaylor_dominated_isCauchy _ (fun n => (h n).1),
    cutTaylor_dominated_isCauchy _ (fun n => (h n).2)⟩

/-- Cosine on arbitrary constructive real cuts, as a Taylor limit. -/
def cutCos (x : CutReal) : CutReal :=
  limitOfCutCauchy _ (trigTaylor_cutTrigTaylorSum_cauchy x).1

/-- Sine on arbitrary constructive real cuts, as a Taylor limit. -/
def cutSin (x : CutReal) : CutReal :=
  limitOfCutCauchy _ (trigTaylor_cutTrigTaylorSum_cauchy x).2

theorem cutCosTaylorSum_converges (x : CutReal) : CutConvergesTo (cutCosTaylorSum x) (cutCos x) :=
  limitOfCutCauchy_converges _

theorem cutSinTaylorSum_converges (x : CutReal) : CutConvergesTo (cutSinTaylorSum x) (cutSin x) :=
  limitOfCutCauchy_converges _

private theorem cutTrigTaylorTerm_zero_succ (n : ℕ) :
    cutTrigTaylorTerm 0 (n + 1) = (0, 0) := by
  simp only [cutTrigTaylorTerm, mul_zero, zero_mul]

private theorem cutCosTaylorSum_zero_succ (n : ℕ) : cutCosTaylorSum 0 (n + 1) = 1 := by
  induction n with
  | zero => change (0 : CutReal) + 1 = 1; exact _root_.zero_add 1
  | succ n ih =>
    change cutCosTaylorSum 0 (n + 1) + (cutTrigTaylorTerm 0 (n + 1)).1 = 1
    rw [ih, cutTrigTaylorTerm_zero_succ, _root_.add_zero]

private theorem cutSinTaylorSum_zero (n : ℕ) : cutSinTaylorSum 0 n = 0 := by
  induction n with
  | zero => rfl
  | succ n ih =>
    change cutSinTaylorSum 0 n + (cutTrigTaylorTerm 0 n).2 = 0
    rw [ih, _root_.zero_add]
    cases n with
    | zero => rfl
    | succ n => rw [cutTrigTaylorTerm_zero_succ]

theorem cutCos_zero : cutCos 0 = 1 := by
  apply (cutCosTaylorSum_converges 0).unique
  intro ε hε
  refine ⟨1, fun n hn => ?_⟩
  have he : cutCosTaylorSum 0 n = 1 := by
    cases n with
    | zero => cases hn
    | succ n => exact cutCosTaylorSum_zero_succ n
  rw [he]
  have h : (1 : CutReal) ≤ 1 + ofBase ε :=
    le_add_of_nonneg_right (ofBase_le_iff.mpr hε.le)
  exact ⟨h, h⟩

theorem cutSin_zero : cutSin 0 = 0 := by
  apply (cutSinTaylorSum_converges 0).unique
  intro ε hε
  refine ⟨0, fun n _ => ?_⟩
  rw [cutSinTaylorSum_zero n]
  have h : (0 : CutReal) ≤ 0 + ofBase ε :=
    le_add_of_nonneg_right (ofBase_le_iff.mpr hε.le)
  exact ⟨h, h⟩

private theorem cutTrigTaylorTerm_neg (x : CutReal) (n : ℕ) :
    (cutTrigTaylorTerm (-x) n).1 = (cutTrigTaylorTerm x n).1 ∧
      (cutTrigTaylorTerm (-x) n).2 = -(cutTrigTaylorTerm x n).2 := by
  induction n with
  | zero => exact ⟨rfl, neg_zero.symm⟩
  | succ n ih =>
    simp only [cutTrigTaylorTerm, ih.1, ih.2]
    constructor <;> ring

private theorem cutCosTaylorSum_neg (x : CutReal) (n : ℕ) :
    cutCosTaylorSum (-x) n = cutCosTaylorSum x n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    change cutCosTaylorSum (-x) n + (cutTrigTaylorTerm (-x) n).1 =
      cutCosTaylorSum x n + (cutTrigTaylorTerm x n).1
    rw [ih, (cutTrigTaylorTerm_neg x n).1]

private theorem cutSinTaylorSum_neg (x : CutReal) (n : ℕ) :
    cutSinTaylorSum (-x) n = -cutSinTaylorSum x n := by
  induction n with
  | zero => exact neg_zero.symm
  | succ n ih =>
    change cutSinTaylorSum (-x) n + (cutTrigTaylorTerm (-x) n).2 =
      -(cutSinTaylorSum x n + (cutTrigTaylorTerm x n).2)
    rw [ih, (cutTrigTaylorTerm_neg x n).2]
    abel

theorem cutCos_neg (x : CutReal) : cutCos (-x) = cutCos x := by
  apply (cutCosTaylorSum_converges (-x)).unique
  rw [show cutCosTaylorSum (-x) = cutCosTaylorSum x from funext (cutCosTaylorSum_neg x)]
  exact cutCosTaylorSum_converges x

theorem cutSin_neg (x : CutReal) : cutSin (-x) = -cutSin x := by
  apply (cutSinTaylorSum_converges (-x)).unique
  apply cutConvergesTo_iff_dist.mpr
  intro ε hε
  obtain ⟨N, hN⟩ := cutConvergesTo_iff_dist.mp (cutSinTaylorSum_converges x) ε hε
  refine ⟨N, fun n hn => ?_⟩
  change cutAbs (cutSinTaylorSum (-x) n - -cutSin x) ≤ ofBase ε
  rw [cutSinTaylorSum_neg,
    show -cutSinTaylorSum x n - -cutSin x = -(cutSinTaylorSum x n - cutSin x) by abel,
    cutAbs_neg]
  exact hN n hn

end PhiMeans.ChoiceFree
