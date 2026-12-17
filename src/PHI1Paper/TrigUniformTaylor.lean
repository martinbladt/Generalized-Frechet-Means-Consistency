module

public import PHI1Paper.TrigTaylor
public import PHI1ACFree.Native.Geometry.ChoiceFreeCutEuclideanMetric

@[expose] public section

/-! # Derivatives of the cut-valued trigonometric Taylor series -/

namespace PhiMeans.ChoiceFree.CutEuclidean

open BracketedReal

local notation "Q" => ConstructiveRational
local notation "C" => CutReal
attribute [local instance 2000] BracketedReal.orderedRingOfStrictLinearOrder

private local instance (priority := 2000) : IsOrderedAddMonoid Q :=
  ConstructiveRational.instIsOrderedAddMonoid

private theorem qOnePos : 0 < (1 : Q) :=
  ConstructiveRational.zero_lt_fraction_one

private local instance : NoMaxOrder Q :=
  ⟨fun a => ⟨a + 1, lt_add_of_pos_right a qOnePos⟩⟩

private theorem cut_mul_nonneg {a b : C} (ha : 0 ≤ a) (hb : 0 ≤ b) : 0 ≤ a * b :=
  (signedMul_eq_mulNonneg ha hb).symm ▸ mulNonneg_nonneg a b ha hb

private theorem abs_mul_bound {a b A B : C} (ha : cutAbs a ≤ A) (hb : cutAbs b ≤ B) :
    cutAbs (a * b) ≤ A * B :=
  (cutAbs_mul_le a b).trans (mul_le_mul_of_nonnegative (cutAbs_nonneg a) (cutAbs_nonneg b) ha hb)

private theorem abs_base_nonneg_le {r : Q} (hr : 0 ≤ r) : cutAbs (ofBase r) ≤ ofBase r := by
  have hr' : (0 : C) ≤ ofBase r := ofBase_le_iff.mpr hr
  exact (cutAbs_le_iff hr').mpr ⟨le_rfl, (neg_nonpos.mpr hr').trans hr'⟩

private def cosineCoefficient (x : C) (n : ℕ) : C := (cutTrigTaylorTerm x n).1

private def sineCoefficient (x : C) (n : ℕ) : C := (cutTrigTaylorTerm x n).2

private def cosineTermRemainder (x h : C) (n : ℕ) : C :=
  cosineCoefficient (x + h) (n + 1) - cosineCoefficient x (n + 1) + h * sineCoefficient x n

private def sineTermRemainder (x h : C) (n : ℕ) : C :=
  sineCoefficient (x + h) (n + 1) - sineCoefficient x (n + 1) - h * cosineCoefficient x n

private theorem reciprocal_zero : natReciprocal 0 = 1 := by
  simpa only [Nat.zero_add, Nat.cast_one, mul_one] using natReciprocal_mul_cast 0

private theorem remainder_zero (x h : C) :
    cosineTermRemainder x h 0 = 0 ∧ sineTermRemainder x h 0 = 0 := by
  constructor
  · simp only [cosineTermRemainder, cosineCoefficient, sineCoefficient, cutTrigTaylorTerm,
      neg_zero, zero_mul, mul_zero, sub_self, _root_.zero_add]
  · simp only [sineTermRemainder, sineCoefficient, cosineCoefficient, cutTrigTaylorTerm, one_mul,
      reciprocal_zero, show (ofBase (1 : Q) : C) = 1 from rfl, mul_one, add_sub_cancel_left, sub_self]

private theorem reciprocal_step_q (n : ℕ) :
    natReciprocal n - natReciprocal n * natReciprocal (n + 1) = natReciprocal (n + 1) := by
  let A := natReciprocal n
  let B := natReciprocal (n + 1)
  let N := ((n + 1 + 1 : ℕ) : Q)
  have han : A * N = 1 + A := by
    rw [show N = ((n + 1 : ℕ) : Q) + 1 from Nat.cast_succ (n + 1), mul_add,
      show A * ((n + 1 : ℕ) : Q) = 1 from natReciprocal_mul_cast n, mul_one]
  have hbn : B * N = 1 := natReciprocal_mul_cast (n + 1)
  have he : (A - A * B) * N = B * N := by
    rw [sub_mul, han, mul_assoc A, hbn, mul_one, add_sub_cancel_right]
  have h := congrArg (· * B) he
  have hi : N * B = 1 := (mul_comm N B).trans hbn
  simpa only [mul_assoc, hi, mul_one] using h

private theorem reciprocal_step (n : ℕ) :
    (ofBase (natReciprocal n) : C) - ofBase (natReciprocal n) * ofBase (natReciprocal (n + 1)) =
      ofBase (natReciprocal (n + 1)) := by
  simp only [← ofBase_mul, sub_eq_add_neg, ← ofBase_neg, ← ofBase_add]
  exact congrArg ofBase (reciprocal_step_q n)

private theorem cosineRemainder_succ (x h : C) (n : ℕ) :
    cosineTermRemainder x h (n + 1) =
      (-(x + h) * sineTermRemainder x h n - h * h * cosineCoefficient x n) * ofBase (natReciprocal (n + 1)) := by
  let A : C := ofBase (natReciprocal n)
  let B : C := ofBase (natReciprocal (n + 1))
  let target := (-(x + h) * sineTermRemainder x h n - h * h * cosineCoefficient x n) * B
  change cosineTermRemainder x h (n + 1) = target
  calc
    _ = target + h * x * cosineCoefficient x n * (A - A * B - B) := by
      unfold target A B cosineTermRemainder sineTermRemainder
      simp only [cosineCoefficient, sineCoefficient, cutTrigTaylorTerm]
      ring
    _ = target := by rw [show A - A * B = B from reciprocal_step n, sub_self, mul_zero, _root_.add_zero]

private theorem sineRemainder_succ (x h : C) (n : ℕ) :
    sineTermRemainder x h (n + 1) =
      ((x + h) * cosineTermRemainder x h n - h * h * sineCoefficient x n) * ofBase (natReciprocal (n + 1)) := by
  let A : C := ofBase (natReciprocal n)
  let B : C := ofBase (natReciprocal (n + 1))
  let target := ((x + h) * cosineTermRemainder x h n - h * h * sineCoefficient x n) * B
  change sineTermRemainder x h (n + 1) = target
  calc
    _ = target + h * x * sineCoefficient x n * (A - A * B - B) := by
      unfold target A B cosineTermRemainder sineTermRemainder
      simp only [cosineCoefficient, sineCoefficient, cutTrigTaylorTerm]
      ring
    _ = target := by rw [show A - A * B = B from reciprocal_step n, sub_self, mul_zero, _root_.add_zero]

private theorem expTaylor_majorant_step {R : Q} (hR : 0 ≤ R) (n : ℕ) :
    (R * expTaylorTerm R n + expTaylorTerm R (n + 1)) * natReciprocal (n + 2) ≤
      expTaylorTerm R (n + 1) := by
  let E := expTaylorTerm R (n + 1)
  have he : 0 ≤ E := expTaylorTerm_nonneg hR _
  have hE : (((n + 1 : ℕ) : Q)) * E = R * expTaylorTerm R n := calc
    _ = (natReciprocal n * ((n + 1 : ℕ) : Q)) * (R * expTaylorTerm R n) := by
      unfold E
      rw [expTaylorTerm]
      ac_rfl
    _ = _ := by rw [natReciprocal_mul_cast, one_mul]
  have hcast : ((n + 2 : ℕ) : Q) ≤ ((n + 2 + 1 : ℕ) : Q) := by
    rw [Nat.cast_succ]
    exact le_add_of_nonneg_right qOnePos.le
  have hcoef := mul_le_mul_of_nonneg_left hcast (natReciprocal_pos (n + 2)).le
  rw [natReciprocal_mul_cast] at hcoef
  change (R * expTaylorTerm R n + E) * natReciprocal (n + 2) ≤ E
  calc
    _ = E * (natReciprocal (n + 2) * ((n + 2 : ℕ) : Q)) := by
      rw [← hE, show ((n + 2 : ℕ) : Q) = ((n + 1 : ℕ) : Q) + 1 by rw [Nat.cast_succ]]
      ring
    _ ≤ E * 1 := mul_le_mul_of_nonneg_left hcoef he
    _ = E := mul_one _

set_option maxHeartbeats 600000 in
private theorem remainders_le (x h : C) {R : Q} (hR : 0 ≤ R)
    (hx : cutAbs x ≤ ofBase R) (hxh : cutAbs (x + h) ≤ ofBase R) (n : ℕ) :
    cutAbs (cosineTermRemainder x h (n + 1)) ≤
        (cutAbs h * cutAbs h) * ofBase (expTaylorTerm R n) ∧
      cutAbs (sineTermRemainder x h (n + 1)) ≤
        (cutAbs h * cutAbs h) * ofBase (expTaylorTerm R n) := by
  let A := cutAbs h * cutAbs h
  have hA : 0 ≤ A := cut_mul_nonneg (cutAbs_nonneg h) (cutAbs_nonneg h)
  induction n with
  | zero =>
    have hrec : natReciprocal 1 ≤ (1 : Q) := by decide
    have hcZero : cosineTermRemainder x h 1 = -(h * h) * ofBase (natReciprocal 1) := by
      rw [cosineRemainder_succ, (remainder_zero x h).2, mul_zero, zero_sub]
      change -(h * h * 1) * _ = _
      rw [mul_one]
    have hsZero : sineTermRemainder x h 1 = 0 := by
      rw [sineRemainder_succ, (remainder_zero x h).1, mul_zero]
      change (0 - h * h * 0) * _ = _
      rw [mul_zero, sub_zero, zero_mul]
    change cutAbs (cosineTermRemainder x h 1) ≤ A * ofBase (1 : Q) ∧
      cutAbs (sineTermRemainder x h 1) ≤ A * ofBase (1 : Q)
    rw [show (ofBase (1 : Q) : C) = 1 from rfl, mul_one, hcZero, hsZero]
    have hh : cutAbs (-(h * h)) ≤ A := (cutAbs_neg _).trans_le (cutAbs_mul_le _ _)
    have hbase := (abs_base_nonneg_le (natReciprocal_pos 1).le).trans (ofBase_le_iff.mpr hrec)
    simpa only [mul_one, (cutAbs_eq_zero_iff (0 : C)).mpr rfl] using
      (show cutAbs (-(h * h) * ofBase (natReciprocal 1)) ≤ A * 1 ∧ 0 ≤ A from
        ⟨abs_mul_bound hh hbase, hA⟩)
  | succ n ih =>
    have hcoef := abs_base_nonneg_le (natReciprocal_pos (n + 2)).le
    have hbound {u v : C} (hu : cutAbs u ≤ A * ofBase (expTaylorTerm R n))
        (hv : cutAbs v ≤ ofBase (expTaylorTerm R (n + 1))) {z : C} (hz : cutAbs z ≤ ofBase R) :
        cutAbs ((z * u - h * h * v) * ofBase (natReciprocal (n + 2))) ≤
          A * ofBase (expTaylorTerm R (n + 1)) := by
      have hh : cutAbs (h * h * v) ≤ A * ofBase (expTaylorTerm R (n + 1)) :=
        abs_mul_bound (cutAbs_mul_le h h) hv
      have hsum : cutAbs (z * u - h * h * v) ≤
          ofBase R * (A * ofBase (expTaylorTerm R n)) +
            A * ofBase (expTaylorTerm R (n + 1)) := by
        rw [sub_eq_add_neg]
        exact (cutAbs_add_le _ _).trans (_root_.add_le_add (abs_mul_bound hz hu)
          ((cutAbs_neg _).trans_le hh))
      calc
        _ ≤ _ := abs_mul_bound hsum hcoef
        _ = A * ofBase ((R * expTaylorTerm R n + expTaylorTerm R (n + 1)) *
            natReciprocal (n + 2)) := by
          simp only [ofBase_add, ofBase_mul]
          ring
        _ ≤ _ := mul_le_mul_of_nonnegative hA (ofBase_le_iff.mpr (mul_nonneg
          (add_nonneg (mul_nonneg hR (expTaylorTerm_nonneg hR n)) (expTaylorTerm_nonneg hR _))
          (natReciprocal_pos (n + 2)).le)) le_rfl (ofBase_le_iff.mpr (expTaylor_majorant_step hR n))
    have ht := cutTrigTaylorTerm_le_expTaylorTerm x hR hx (n + 1)
    rw [cosineRemainder_succ x h (n + 1), sineRemainder_succ x h (n + 1)]
    have hneg : cutAbs (-(x + h)) ≤ ofBase R := (cutAbs_neg _).trans_le hxh
    constructor
    · exact hbound (u := sineTermRemainder x h (n + 1))
        (v := cosineCoefficient x (n + 1)) (z := -(x + h)) ih.2 ht.1 hneg
    · exact hbound (u := cosineTermRemainder x h (n + 1))
        (v := sineCoefficient x (n + 1)) (z := x + h) ih.1 ht.2 hxh

private theorem cut_converges_add {f g : ℕ → C} {a b : C}
    (hf : CutConvergesTo f a) (hg : CutConvergesTo g b) :
    CutConvergesTo (fun n => f n + g n) (a + b) := by
  apply cutConvergesTo_iff_dist.mpr
  intro ε hε
  have h2 : (0 : Q) < 1 + 1 := add_pos qOnePos qOnePos
  let δ := fieldRatio ε (1 + 1)
  have hδ : 0 < δ := fieldRatio_pos hε h2
  have he : δ + δ = ε := by
    simpa only [mul_add, mul_one] using fieldRatio_mul_cancel ε (1 + 1) h2.ne'
  obtain ⟨Nf, hNf⟩ := cutConvergesTo_iff_dist.mp hf δ hδ
  obtain ⟨Ng, hNg⟩ := cutConvergesTo_iff_dist.mp hg δ hδ
  refine ⟨max Nf Ng, fun n hn => ?_⟩
  have hfδ := hNf n ((Nat.le_max_left Nf Ng).trans hn)
  have hgδ := hNg n ((Nat.le_max_right Nf Ng).trans hn)
  change cutAbs (f n + g n - (a + b)) ≤ ofBase ε
  rw [show f n + g n - (a + b) = (f n - a) + (g n - b) by abel]
  calc
    _ ≤ cutAbs (f n - a) + cutAbs (g n - b) := cutAbs_add_le _ _
    _ ≤ ofBase δ + ofBase δ := _root_.add_le_add hfδ hgδ
    _ = _ := by rw [← ofBase_add, he]

private theorem cut_converges_neg {f : ℕ → C} {a : C} (hf : CutConvergesTo f a) :
    CutConvergesTo (fun n => -f n) (-a) := by
  apply cutConvergesTo_iff_dist.mpr
  intro ε hε
  obtain ⟨N, hN⟩ := cutConvergesTo_iff_dist.mp hf ε hε
  refine ⟨N, fun n hn => ?_⟩
  change cutAbs (-f n - -a) ≤ ofBase ε
  rw [show -f n - -a = -(f n - a) by abel, cutAbs_neg]
  exact hN n hn

private theorem cut_converges_sub {f g : ℕ → C} {a b : C}
    (hf : CutConvergesTo f a) (hg : CutConvergesTo g b) :
    CutConvergesTo (fun n => f n - g n) (a - b) := by
  simpa only [sub_eq_add_neg] using cut_converges_add hf (cut_converges_neg hg)

private theorem cut_converges_shift {f : ℕ → C} {a : C} (hf : CutConvergesTo f a) (k : ℕ) :
    CutConvergesTo (fun n => f (n + k)) a := by
  intro ε hε
  obtain ⟨N, hN⟩ := hf ε hε
  exact ⟨N, fun n hn => hN (n + k) (hn.trans (Nat.le_add_right n k))⟩

private theorem cut_converges_const (a : C) : CutConvergesTo (fun _ => a) a := by
  intro ε hε
  have h : a ≤ a + ofBase ε := le_add_of_nonneg_right (ofBase_le_iff.mpr hε.le)
  exact ⟨0, fun _ _ => ⟨h, h⟩⟩

private theorem cutAbs_le_of_limit {f : ℕ → C} {a B : C}
    (hf : CutConvergesTo f a) (h : ∀ n : ℕ, cutAbs (f n) ≤ B) :
    cutAbs a ≤ B := by
  apply le_of_forall_le_add_ofBase
  intro ε hε
  obtain ⟨N, hN⟩ := cutConvergesTo_iff_dist.mp hf ε hε
  have hdist : cutAbs (a - f N) ≤ ofBase ε := by
    rw [← cutAbs_neg, neg_sub]
    exact hN N le_rfl
  calc
    cutAbs a = cutAbs (f N + (a - f N)) := congrArg cutAbs (by abel)
    _ ≤ cutAbs (f N) + cutAbs (a - f N) := cutAbs_add_le _ _
    _ ≤ _ := _root_.add_le_add (h N) hdist

private theorem cosineSum_remainder (x h : C) (n : ℕ) :
    cutCosTaylorSum (x + h) (n + 2) - cutCosTaylorSum x (n + 2) +
      h * cutSinTaylorSum x (n + 1) = partialSum (fun j => cosineTermRemainder x h (j + 1)) n := by
  induction n with
  | zero =>
    simp only [cutCosTaylorSum, cutSinTaylorSum, partialSum, cutTrigTaylorTerm, neg_zero,
      zero_mul, mul_zero, _root_.add_zero, sub_self]
  | succ n ih =>
    change (cutCosTaylorSum (x + h) (n + 2) + cosineCoefficient (x + h) (n + 2)) -
      (cutCosTaylorSum x (n + 2) + cosineCoefficient x (n + 2)) +
      h * (cutSinTaylorSum x (n + 1) + sineCoefficient x (n + 1)) =
      partialSum (fun j => cosineTermRemainder x h (j + 1)) n + cosineTermRemainder x h (n + 1)
    rw [← ih, cosineTermRemainder]
    ring

private theorem sineSum_remainder (x h : C) (n : ℕ) :
    cutSinTaylorSum (x + h) (n + 2) - cutSinTaylorSum x (n + 2) -
      h * cutCosTaylorSum x (n + 1) = partialSum (fun j => sineTermRemainder x h (j + 1)) n := by
  induction n with
  | zero =>
    simp only [cutCosTaylorSum, cutSinTaylorSum, partialSum, cutTrigTaylorTerm, one_mul,
      _root_.zero_add, reciprocal_zero, show (ofBase (1 : Q) : C) = 1 from rfl, mul_one]
    abel
  | succ n ih =>
    change (cutSinTaylorSum (x + h) (n + 2) + sineCoefficient (x + h) (n + 2)) -
      (cutSinTaylorSum x (n + 2) + sineCoefficient x (n + 2)) -
      h * (cutCosTaylorSum x (n + 1) + cosineCoefficient x (n + 1)) =
      partialSum (fun j => sineTermRemainder x h (j + 1)) n + sineTermRemainder x h (n + 1)
    rw [← ih, sineTermRemainder]
    ring

private theorem expTaylorPartialSum_mono_indices {R : Q} (hR : 0 ≤ R) {n m : ℕ} (hnm : n ≤ m) :
    expTaylorPartialSum R n ≤ expTaylorPartialSum R m := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hnm
  induction k with
  | zero => rw [Nat.add_zero]
  | succ k ih =>
    have h : expTaylorPartialSum R (n + k) ≤ expTaylorPartialSum R (n + k + 1) :=
      le_add_of_nonneg_right (expTaylorTerm_nonneg hR (n + k))
    exact (ih (Nat.le_add_right n k)).trans h

private theorem exists_pos_expTaylor_bound (R : Q) (hR : 0 ≤ R) :
    ∃ B : Q, 0 < B ∧ ∀ n : ℕ, expTaylorPartialSum R n ≤ B := by
  obtain ⟨N, hN⟩ := isBaseCauchy_expTaylorPartialSum R 1 qOnePos
  have hS0 : 0 ≤ expTaylorPartialSum R N :=
    expTaylorPartialSum_mono_indices hR (Nat.zero_le N)
  refine ⟨expTaylorPartialSum R N + 1, add_pos_of_nonneg_of_pos hS0 qOnePos, fun n => ?_⟩
  rcases Nat.le_total N n with h | h
  · exact (hN n h N le_rfl).le
  · exact (expTaylorPartialSum_mono_indices hR h).trans (le_add_of_nonneg_right qOnePos.le)

private theorem abs_partialSum_of_scaled_majorant (f : ℕ → C) (A : C) (R : Q)
    (hf : ∀ n, cutAbs (f n) ≤ A * ofBase (expTaylorTerm R n)) (n : ℕ) :
    cutAbs (partialSum f n) ≤ A * ofBase (expTaylorPartialSum R n) := by
  induction n with
  | zero =>
    change cutAbs (0 : C) ≤ A * 0
    rw [(cutAbs_eq_zero_iff (0 : C)).mpr rfl, mul_zero]
  | succ n ih =>
    calc
      _ ≤ cutAbs (partialSum f n) + cutAbs (f n) := cutAbs_add_le _ _
      _ ≤ A * ofBase (expTaylorPartialSum R n) + A * ofBase (expTaylorTerm R n) :=
        _root_.add_le_add ih (hf n)
      _ = _ := by
        change _ = A * ofBase (expTaylorPartialSum R n + expTaylorTerm R n)
        rw [ofBase_add, mul_add]

private theorem trig_quadratic_remainder (x h : C) {R B : Q} (hR : 0 ≤ R)
    (hx : cutAbs x ≤ ofBase R) (hxh : cutAbs (x + h) ≤ ofBase R)
    (hB : ∀ n, expTaylorPartialSum R n ≤ B) :
    cutAbs (cutCos (x + h) - cutCos x + h * cutSin x) ≤ (cutAbs h * cutAbs h) * ofBase B ∧
      cutAbs (cutSin (x + h) - cutSin x - h * cutCos x) ≤ (cutAbs h * cutAbs h) * ofBase B := by
  let A := cutAbs h * cutAbs h
  have hA : 0 ≤ A := cut_mul_nonneg (cutAbs_nonneg h) (cutAbs_nonneg h)
  have hRsum (n : ℕ) : 0 ≤ (ofBase (expTaylorPartialSum R n) : C) :=
    ofBase_le_iff.mpr (expTaylorPartialSum_mono_indices hR (Nat.zero_le n))
  have hCosBound (n : ℕ) : cutAbs (partialSum (fun j => cosineTermRemainder x h (j + 1)) n) ≤
      A * ofBase B :=
    (abs_partialSum_of_scaled_majorant _ A R (fun j => (remainders_le x h hR hx hxh j).1) n).trans
      (mul_le_mul_of_nonnegative hA (hRsum n) le_rfl (ofBase_le_iff.mpr (hB n)))
  have hSinBound (n : ℕ) : cutAbs (partialSum (fun j => sineTermRemainder x h (j + 1)) n) ≤
      A * ofBase B :=
    (abs_partialSum_of_scaled_majorant _ A R (fun j => (remainders_le x h hR hx hxh j).2) n).trans
      (mul_le_mul_of_nonnegative hA (hRsum n) le_rfl (ofBase_le_iff.mpr (hB n)))
  have hCosSeq := cut_converges_add
    (cut_converges_sub (cut_converges_shift (cutCosTaylorSum_converges (x + h)) 2)
      (cut_converges_shift (cutCosTaylorSum_converges x) 2))
    ((cut_converges_const h).mul (cut_converges_shift (cutSinTaylorSum_converges x) 1))
  have hSinSeq := cut_converges_sub
    (cut_converges_sub (cut_converges_shift (cutSinTaylorSum_converges (x + h)) 2)
      (cut_converges_shift (cutSinTaylorSum_converges x) 2))
    ((cut_converges_const h).mul (cut_converges_shift (cutCosTaylorSum_converges x) 1))
  exact ⟨cutAbs_le_of_limit hCosSeq (fun n => (congrArg cutAbs (cosineSum_remainder x h n)).trans_le
      (hCosBound n)),
    cutAbs_le_of_limit hSinSeq (fun n => (congrArg cutAbs (sineSum_remainder x h n)).trans_le
      (hSinBound n))⟩

/-- On each bounded cut interval the trigonometric values and their
quadratic Taylor errors admit a common rational majorant. -/
theorem cutTrig_uniformTaylor_estimate (R : Q) (hR : 0 ≤ R) :
    ∃ B : Q, 0 < B ∧
      (∀ x : C, cutAbs x ≤ ofBase R → cutAbs (cutCos x) ≤ ofBase B ∧ cutAbs (cutSin x) ≤ ofBase B) ∧
      (∀ x h : C, cutAbs x ≤ ofBase R → cutAbs (x + h) ≤ ofBase R →
        cutAbs (cutCos (x + h) - cutCos x + h * cutSin x) ≤ (cutAbs h * cutAbs h) * ofBase B ∧
        cutAbs (cutSin (x + h) - cutSin x - h * cutCos x) ≤ (cutAbs h * cutAbs h) * ofBase B) := by
  obtain ⟨B, hB, hBsum⟩ := exists_pos_expTaylor_bound R hR
  refine ⟨B, hB, ?_, fun x h hx hxh => trig_quadratic_remainder x h hR hx hxh hBsum⟩
  have hlimit {f : ℕ → C} {v : C} (hconv : CutConvergesTo (partialSum f) v)
      (hf : ∀ i, cutAbs (f i) ≤ ofBase (expTaylorTerm R i)) : cutAbs v ≤ ofBase B := by
    apply cutAbs_le_of_limit hconv
    intro n
    have h := abs_partialSum_of_scaled_majorant f 1 R (fun j => by simpa only [one_mul] using hf j) n
    rw [one_mul] at h
    exact h.trans (ofBase_le_iff.mpr (hBsum n))
  intro x hx
  have h := cutTrigTaylorTerm_le_expTaylorTerm x hR hx
  exact ⟨hlimit (cutCosTaylorSum_converges x) (fun n => (h n).1),
    hlimit (cutSinTaylorSum_converges x) (fun n => (h n).2)⟩

end PhiMeans.ChoiceFree.CutEuclidean
