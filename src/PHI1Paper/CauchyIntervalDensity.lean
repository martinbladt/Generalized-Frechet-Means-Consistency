module

public import PHI1Paper.TrigPi
public import PHI1Paper.BorelDistanceTools
public import PHI1Paper.LossWindowCompletion

@[expose] public section

/-! # The supplied standard Cauchy law by its actual interval density

The law is specified on every rational interval by uniform Riemann sums
of the literal density `1/(1+x*x)`, with the normalization factor pi.
No tail estimate or moment conclusion is assumed. Existence of this
continuous probability is deliberately separate from the conditional
choice-free analysis of it.
-/

namespace PhiMeans.ChoiceFree.PHI1.Cauchy
open Set BracketedReal CutEuclidean PHI1ACFree.CompactAnalysis
set_option autoImplicit false
local notation "C" => CutReal
local notation "Q" => ConstructiveRational
local notation "q" => (ofBase : Q → C)
private local instance : IsOrderedRing C := FiniteMeasurablePartition.cutOrderedRing
private local instance (priority := 2000) : IsOrderedRing Q :=
  BracketedReal.orderedRingOfStrictLinearOrder
private local instance (priority := 2000) : NoMaxOrder Q :=
  ⟨fun a => ⟨a+1,lt_add_of_pos_right a ConstructiveRational.zero_lt_fraction_one⟩⟩
private local instance (priority := 2500) : Nontrivial Q :=
  (inferInstance : IsStrictOrderedRing Q).toNontrivial
private local instance (priority := 2500) : Inv Q :=
  (inferInstance : Field Q).toDivisionRing.toDivInvMonoid.toInv
private local instance (priority := 2500) : AddLeftReflectLE Q where
  le_of_add_le_add_left h := IsOrderedCancelAddMonoid.le_of_add_le_add_left _ _ _ h
private local instance (priority := 2500) : AddRightReflectLE Q where
  le_of_add_le_add_right h := IsOrderedCancelAddMonoid.le_of_add_le_add_right _ _ _ h
private local instance (priority := 2500) : AddLeftReflectLE C where
  le_of_add_le_add_left {a _ _} h := by
    have H := BracketedReal.add_le_add (le_rfl : -a ≤ -a) h
    simpa only [← _root_.add_assoc,neg_add_cancel,_root_.zero_add] using H
private local instance (priority := 2500) : AddRightReflectLE C where
  le_of_add_le_add_right {a _ _} h := by
    have H := BracketedReal.add_le_add h (le_rfl : -a ≤ -a)
    simpa only [_root_.add_assoc,add_neg_cancel,_root_.add_zero] using H

theorem rational_inverse_eq_of_mul (a b : Q) (h : a*b=1) : a⁻¹=b := by
  have ha : a≠0 := by
    intro hz
    rw [hz,zero_mul] at h
    exact ConstructiveRational.one_ne_zero h.symm
  have H := congrArg (fun z : Q => a⁻¹*z) h
  rw [← mul_assoc,inv_mul_cancel₀ ha,one_mul,mul_one] at H
  exact H.symm

/-- The generic division bridge performs classical case decisions. The
native rational order supplies the explicit decisions used here. -/
@[reducible] def rationalDivisionCommMonoid : DivisionCommMonoid Q where
  toDivInvMonoid := (inferInstance : Field Q).toDivisionRing.toDivInvMonoid
  mul_comm := mul_comm
  inv_inv a := by
    by_cases ha : a=0
    · rw [ha,inv_zero,inv_zero]
    · exact rational_inverse_eq_of_mul _ _ (inv_mul_cancel₀ ha)
  mul_inv_rev a b := by
    by_cases ha : a=0
    · rw [ha,zero_mul,inv_zero,mul_zero]
    · by_cases hb : b=0
      · rw [hb,mul_zero,inv_zero,zero_mul]
      · apply rational_inverse_eq_of_mul
        calc
          a*b*(b⁻¹*a⁻¹)=a*(b*b⁻¹)*a⁻¹ := by ac_rfl
          _ = 1 := by rw [mul_inv_cancel₀ hb,mul_one,mul_inv_cancel₀ ha]
  inv_eq_of_mul := rational_inverse_eq_of_mul

theorem rationalNoZeroDivisors : NoZeroDivisors Q := {
  eq_zero_or_eq_zero_of_mul_eq_zero {a b} h := by
    by_cases ha : a=0
    · exact Or.inl ha
    · right
      have H := congrArg (fun z : Q => a⁻¹*z) h
      rw [← mul_assoc,inv_mul_cancel₀ ha,one_mul,mul_zero] at H
      exact H
}

private local instance (priority := 3000) : DivisionCommMonoid Q := rationalDivisionCommMonoid
private local instance (priority := 3000) : NoZeroDivisors Q := rationalNoZeroDivisors

theorem rational_inverse_positive {a : Q} (ha : 0<a) : 0<a⁻¹ := by
  apply lt_of_not_ge
  intro h
  have H := mul_le_mul_of_nonneg_left h ha.le
  rw [mul_inv_cancel₀ ha.ne',mul_zero] at H
  exact (not_le_of_gt (by decide : (0 : Q)<1)) H

theorem rational_inverse_antitone {a b : Q} (hb : 0<b) (hba : b≤a) : a⁻¹≤b⁻¹ := by
  have ha : 0<a := hb.trans_le hba
  have hip : 0 ≤ a⁻¹*b⁻¹ :=
    mul_nonneg (rational_inverse_positive ha).le (rational_inverse_positive hb).le
  calc
    a⁻¹ = (a⁻¹*b⁻¹)*b := by rw [mul_assoc,inv_mul_cancel₀ hb.ne',mul_one]
    _ ≤ (a⁻¹*b⁻¹)*a := mul_le_mul_of_nonneg_left hba hip
    _ = (a⁻¹*a)*b⁻¹ := by ac_rfl
    _ = b⁻¹ := by rw [inv_mul_cancel₀ ha.ne',one_mul]

/-- The literal unnormalized standard Cauchy density at rational nodes. -/
def rationalDensity (t : Q) : Q := (1+t*t)⁻¹

theorem rationalDensity_nonnegative (t : Q) : 0 ≤ rationalDensity t :=
  (rational_inverse_positive
    (lt_add_of_pos_of_le (by decide : (0 : Q) < 1) (mul_self_nonneg t))).le

theorem rationalDensity_le_one (t : Q) : rationalDensity t ≤ 1 := by
  have hp : 0 < 1+t*t := lt_add_of_pos_of_le (by decide : (0 : Q) < 1) (mul_self_nonneg t)
  have hD : (1 : Q) ≤ 1+t*t := le_add_of_nonneg_right (mul_self_nonneg t)
  have h := mul_le_mul_of_nonneg_left hD
    (rational_inverse_positive hp).le
  simpa only [rationalDensity,mul_one,inv_mul_cancel₀ hp.ne'] using h

theorem rationalDensity_antitone_nonnegative {x y : Q} (hx : 0 ≤ x) (hxy : x ≤ y) :
    rationalDensity y ≤ rationalDensity x := by
  apply rational_inverse_antitone (lt_add_of_pos_of_le (by decide : (0 : Q) < 1) (mul_self_nonneg x))
  exact add_le_add (le_rfl : (1 : Q) ≤ 1) (mul_le_mul hxy hxy hx (hx.trans hxy))

def riemannWidth (a b : Q) (n : ℕ) : Q := (b-a)*natReciprocal n
def riemannNode (a b : Q) (n i : ℕ) : Q := a+(i : Q)*riemannWidth a b n
def riemannSum (a b : Q) (n : ℕ) : Q :=
  riemannWidth a b n * partialSum (fun i => rationalDensity (riemannNode a b n i)) (n+1)

theorem riemannWidth_nonnegative {a b : Q} (hab : a ≤ b) (n : ℕ) :
    0 ≤ riemannWidth a b n := mul_nonneg (sub_nonneg.mpr hab) (natReciprocal_pos n).le

theorem riemannWidth_count (a b : Q) (n : ℕ) :
    riemannWidth a b n * ((n+1 : ℕ) : Q)=b-a := by
  rw [riemannWidth,mul_assoc,natReciprocal_mul_cast,mul_one]

theorem riemannNode_mem {a b : Q} (hab : a ≤ b) {n i : ℕ} (hi : i ≤ n+1) :
    a ≤ riemannNode a b n i ∧ riemannNode a b n i ≤ b := by
  have hw := riemannWidth_nonnegative hab n
  refine ⟨le_add_of_nonneg_right (mul_nonneg (constructiveRational_natCast_nonnegative i) hw),?_⟩
  calc
    _ ≤ a+((n+1 : ℕ) : Q)*riemannWidth a b n :=
      add_le_add (le_rfl : a ≤ a)
        (mul_le_mul_of_nonneg_right (metricWindows_rational_natCast_mono hi) hw)
    _ = b := by rw [mul_comm,riemannWidth_count]; ring

private theorem partialSum_lower {f : ℕ → Q} {c : Q} (n : ℕ)
    (h : ∀ i < n, c ≤ f i) : (n : Q)*c ≤ partialSum f n := by
  induction n with
  | zero => simp only [Nat.cast_zero,zero_mul,partialSum,_root_.le_refl]
  | succ n ih =>
    rw [partialSum,Nat.cast_succ,add_mul,one_mul]
    exact add_le_add (ih (fun i hi => h i (Nat.lt_succ_of_lt hi))) (h n (Nat.lt_succ_self n))

private theorem partialSum_upper {f : ℕ → Q} {c : Q} (n : ℕ)
    (h : ∀ i < n, f i ≤ c) : partialSum f n ≤ (n : Q)*c := by
  induction n with
  | zero => simp only [Nat.cast_zero,zero_mul,partialSum,_root_.le_refl]
  | succ n ih =>
    rw [partialSum,Nat.cast_succ,add_mul,one_mul]
    exact add_le_add (ih (fun i hi => h i (Nat.lt_succ_of_lt hi))) (h n (Nat.lt_succ_self n))

theorem riemannSum_lower {a b : Q} (ha : 0 ≤ a) (hab : a ≤ b) (n : ℕ) :
    (b-a)*rationalDensity b ≤ riemannSum a b n := by
  have h := mul_le_mul_of_nonneg_left (partialSum_lower (n+1) (fun i hi =>
    rationalDensity_antitone_nonnegative (ha.trans (riemannNode_mem hab hi.le).1)
      (riemannNode_mem hab hi.le).2)) (riemannWidth_nonnegative hab n)
  simpa only [riemannSum,← mul_assoc,riemannWidth_count] using h

theorem riemannSum_upper {a b : Q} (hab : a ≤ b) (n : ℕ) : riemannSum a b n ≤ b-a := by
  have h := mul_le_mul_of_nonneg_left
    (partialSum_upper (n+1) (fun i _ => rationalDensity_le_one (riemannNode a b n i)))
    (riemannWidth_nonnegative hab n)
  simpa only [riemannSum,mul_one,riemannWidth_count] using h

/-- The rational half-open interval `(a,b]`, expressed in native cuts. -/
def interval (a b : Q) : Set C := {x | x.lower a ∧ ¬x.lower b}

theorem lowerRay_open (a : Q) : IsCutOpenIn cutDistanceData univ {x : C | x.lower a} := by
  intro x _ hx
  obtain ⟨c,hac,hcx⟩ := x.rounded hx
  obtain ⟨δ,hδ,hδc⟩ := exists_between (sub_pos.mpr hac)
  refine ⟨δ,hδ,fun y _ hNear => ?_⟩
  have hxy := ((cutDistanceData_dist_le_iff (ofBase_le_iff.mpr hδ.le)).mp hNear).1
  have hcy : q (c-δ) ≤ y := by
    rw [sub_eq_add_neg,ofBase_add,ofBase_neg]
    have H := BracketedReal.add_le_add ((ofBase_le_of_lower hcx).trans hxy) (le_rfl : -q δ ≤ -q δ)
    simpa only [BracketedReal.add_assoc,add_neg_cancel,BracketedReal.add_zero] using H
  apply hcy
  change a < c-δ
  exact lt_sub_iff_add_lt.mpr (by
    have H := lt_sub_iff_add_lt.mp hδc
    simpa only [_root_.add_comm] using H)

variable [MeasurableSpace C]

theorem interval_measurable (em : ∀ P : Prop, P ∨ ¬P)
    (hBorel : CutBorelMeasurable (cutDistanceData : DistanceData C C)) (a b : Q) :
    MeasurableSet (interval a b) :=
  measurableSet_inter_of_em em (hBorel _ (lowerRay_open a)) (hBorel _ (lowerRay_open b)).compl

/-- Exact interval-density characterization of a supplied standard Cauchy
probability. All rational interval masses are fixed by the literal
Riemann sums of the density; no asymptotic tail estimate is a premise. -/
structure StandardLaw (em : ∀ P : Prop, P ∨ ¬P)
    (hBorel : CutBorelMeasurable (cutDistanceData : DistanceData C C)) (μ : CutMeasure C) : Prop where
  probability : μ.total=1
  density : ∀ a b : Q, a < b → CutConvergesTo (fun n => q (riemannSum a b n))
    (cutPi*μ.value (interval a b) (interval_measurable em hBorel a b))

theorem interval_mass_lower (em : ∀ P : Prop, P ∨ ¬P)
    (hBorel : CutBorelMeasurable (cutDistanceData : DistanceData C C))
    (μ : CutMeasure C) (hLaw : StandardLaw em hBorel μ) {a b : Q} (ha : 0 ≤ a) (hab : a < b) :
    q ((b-a)*rationalDensity b) ≤ cutPi*μ.value (interval a b) (interval_measurable em hBorel a b) :=
  cutConvergesTo_order_limit
    (UniformSimpleApproximation.cutConvergesTo_constant _) (hLaw.density a b hab)
    (fun n => ofBase_le_iff.mpr (riemannSum_lower ha hab.le n))

theorem interval_mass_upper (em : ∀ P : Prop, P ∨ ¬P)
    (hBorel : CutBorelMeasurable (cutDistanceData : DistanceData C C))
    (μ : CutMeasure C) (hLaw : StandardLaw em hBorel μ) {a b : Q} (hab : a < b) :
    cutPi*μ.value (interval a b) (interval_measurable em hBorel a b) ≤ q (b-a) :=
  cutConvergesTo_order_limit (hLaw.density a b hab)
    (UniformSimpleApproximation.cutConvergesTo_constant _)
    (fun n => ofBase_le_iff.mpr (riemannSum_upper hab.le n))

end PhiMeans.ChoiceFree.PHI1.Cauchy
