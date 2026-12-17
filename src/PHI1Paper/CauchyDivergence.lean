module

public import PHI1Paper.CauchyIntervalDensity
public import PHI1Paper.PositiveIntegralScaling
public import PHI1Paper.AdmissibleLoss

@[expose] public section

/-! # Divergence of every admissible uncentred Cauchy loss

The supplied standard Cauchy law is fixed by its exact interval density.
The dyadic-shell mass estimates and the infinite first moment are proved
here, and convexity then forces every admissible objective to be infinite.
-/

namespace PhiMeans.ChoiceFree.PHI1.Cauchy
open Set BracketedReal CutEuclidean ExtendedCutIntegral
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
private local instance (priority := 3000) : DivisionCommMonoid Q := rationalDivisionCommMonoid
private local instance (priority := 3000) : NoZeroDivisors Q := rationalNoZeroDivisors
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

def dyadic (n : ℕ) : Q := 2^n

theorem dyadic_one_le (n : ℕ) : 1 ≤ dyadic n := by
  induction n with
  | zero => exact le_rfl
  | succ n ih =>
    change 1 ≤ (2 : Q)^(n+1)
    rw [pow_succ]
    exact (mul_le_mul_of_nonneg_left (by decide : (1 : Q) ≤ 2)
      ((by decide : (0 : Q) ≤ 1).trans ih)).trans' (by simpa only [mul_one] using ih)

theorem dyadic_nonnegative (n : ℕ) : 0 ≤ dyadic n :=
  (by decide : (0 : Q) ≤ 1).trans (dyadic_one_le n)

theorem dyadic_succ (n : ℕ) : dyadic (n+1)=2*dyadic n := by
  change (2 : Q)^(n+1)=2*2^n
  rw [pow_succ]
  ring

theorem dyadic_strict_step (n : ℕ) : dyadic n < dyadic (n+1) := by
  rw [dyadic_succ]
  have hp : 0 < dyadic n := (by decide : (0 : Q) < 1).trans_le (dyadic_one_le n)
  simpa only [two_mul] using lt_add_of_pos_right (dyadic n) hp

theorem dyadic_mono : Monotone dyadic := by
  intro i j hij
  induction hij with
  | refl => exact le_rfl
  | @step j _ ih => exact ih.trans (dyadic_strict_step j).le

theorem dyadic_density_weight (n : ℕ) :
    natReciprocal 4 ≤ dyadic n*(dyadic (n+1)-dyadic n)*rationalDensity (dyadic (n+1)) := by
  let a := dyadic n
  have ha : 1 ≤ a := dyadic_one_le n
  have ha0 : 0 ≤ a := dyadic_nonnegative n
  have hs : 1 ≤ a*a := by
    simpa only [one_mul] using mul_le_mul ha ha (by decide : (0 : Q) ≤ 1) ha0
  have hD : 1+(2*a)*(2*a) ≤ 5*(a*a) := by
    have H := add_le_add hs (le_rfl : 4*(a*a) ≤ 4*(a*a))
    calc
      _ = 1+4*(a*a) := by ring
      _ ≤ a*a+4*(a*a) := H
      _ = _ := by ring
  have hp : 0 < 1+(2*a)*(2*a) :=
    lt_add_of_pos_of_le (by decide : (0 : Q) < 1) (mul_self_nonneg (2*a))
  have hc : natReciprocal 4*(1+(2*a)*(2*a)) ≤ a*a := by
    have H := mul_le_mul_of_nonneg_left hD (natReciprocal_pos 4).le
    have h5 : natReciprocal 4*(5 : Q)=1 := natReciprocal_mul_cast 4
    simpa only [← mul_assoc,h5,one_mul] using H
  have H := mul_le_mul_of_nonneg_right hc (rational_inverse_positive hp).le
  rw [mul_assoc,mul_inv_cancel₀ hp.ne',mul_one] at H
  rw [dyadic_succ]
  change natReciprocal 4 ≤ a*(2*a-a)*(1+(2*a)*(2*a))⁻¹
  rw [show 2*a-a=a by ring]
  exact H

variable [MeasurableSpace C]

def shell (n : ℕ) : Set C := interval (dyadic n) (dyadic (n+1))

theorem shell_measurable (em : ∀ P : Prop, P ∨ ¬P)
    (hBorel : CutBorelMeasurable (cutDistanceData : DistanceData C C)) (n : ℕ) :
    MeasurableSet (shell n) := interval_measurable em hBorel _ _

omit [MeasurableSpace C] in
theorem shells_disjoint {i j : ℕ} (hij : i < j) {x : C} (hi : x ∈ shell i)
    (hj : x ∈ shell j) : False :=
  hi.2 (x.downward (dyadic_mono (Nat.succ_le_of_lt hij)) hj.1)

omit [MeasurableSpace C] in
theorem shell_distance_lower (n : ℕ) {x : C} (hx : x ∈ shell n) :
    q (dyadic n) ≤ cutDistanceData.dist 0 x := by
  have h : q (dyadic n) ≤ x := ofBase_le_of_lower hx.1
  have hd : x ≤ cutDistanceData.dist 0 x := by
    rw [cutDistanceData.symmetric]
    change x ≤ cutAbs (x-0)
    rw [sub_zero]
    exact le_cutAbs x
  exact h.trans hd

def shellSimple (em : ∀ P : Prop, P ∨ ¬P)
    (hBorel : CutBorelMeasurable (cutDistanceData : DistanceData C C)) : ℕ → CutSimpleFunction C
  | 0 => CutSimpleFunction.const 0
  | n+1 => (shellSimple em hBorel n).add
      (CutSimpleFunction.relationalIndicator em (shell n) (shell_measurable em hBorel n) (q (dyadic n)))

theorem shellSimple_zero_of_outside (em : ∀ P : Prop, P ∨ ¬P)
    (hBorel : CutBorelMeasurable (cutDistanceData : DistanceData C C)) (n : ℕ) (x : C)
    (h : ∀ i < n, x ∉ shell i) : (shellSimple em hBorel n).toFun x=0 := by
  induction n with
  | zero => rfl
  | succ n ih =>
    change (shellSimple em hBorel n).toFun x+
      (CutSimpleFunction.relationalIndicator em (shell n) (shell_measurable em hBorel n) (q (dyadic n))).toFun x=0
    rw [ih (fun i hi => h i (Nat.lt_succ_of_lt hi)),
      CutSimpleFunction.relationalIndicator_not_mem em _ _ _ (h n (Nat.lt_succ_self n)),_root_.add_zero]

theorem shellSimple_minorant (em : ∀ P : Prop, P ∨ ¬P)
    (hBorel : CutBorelMeasurable (cutDistanceData : DistanceData C C)) (n : ℕ) :
    Minorant (fun x : C => cutDistanceData.dist 0 x) (shellSimple em hBorel n) := by
  intro x
  induction n with
  | zero => exact ⟨le_rfl,cutDistanceData.nonnegative 0 x⟩
  | succ n ih =>
    change 0 ≤ (shellSimple em hBorel n).toFun x+
      (CutSimpleFunction.relationalIndicator em (shell n) (shell_measurable em hBorel n) (q (dyadic n))).toFun x ∧
      (shellSimple em hBorel n).toFun x+
      (CutSimpleFunction.relationalIndicator em (shell n) (shell_measurable em hBorel n) (q (dyadic n))).toFun x ≤ _
    rcases em (x ∈ shell n) with hx | hx
    · rw [CutSimpleFunction.relationalIndicator_mem em _ _ _ hx,
        shellSimple_zero_of_outside em hBorel n x (fun i hi hI => shells_disjoint hi hI hx),
        BracketedReal.zero_add]
      exact ⟨ofBase_le_iff.mpr (dyadic_nonnegative n),shell_distance_lower n hx⟩
    · rw [CutSimpleFunction.relationalIndicator_not_mem em _ _ _ hx,BracketedReal.add_zero]
      exact ih

theorem shell_mass_weight_lower (em : ∀ P : Prop, P ∨ ¬P)
    (hBorel : CutBorelMeasurable (cutDistanceData : DistanceData C C))
    (μ : CutMeasure C) (hLaw : StandardLaw em hBorel μ) (n : ℕ) :
    q (natReciprocal 4) ≤ cutPi*(q (dyadic n)*μ.value (shell n) (shell_measurable em hBorel n)) := by
  change q (natReciprocal 4) ≤ cutPi*(q (dyadic n)*μ.value
    (interval (dyadic n) (dyadic (n+1))) (interval_measurable em hBorel _ _))
  have H := mul_le_mul_of_nonneg_left
    (interval_mass_lower em hBorel μ hLaw (dyadic_nonnegative n) (dyadic_strict_step n))
    (ofBase_le_iff.mpr (dyadic_nonnegative n))
  have hc := ofBase_le_iff.mpr (dyadic_density_weight n)
  apply hc.trans
  calc
    q (dyadic n*(dyadic (n+1)-dyadic n)*rationalDensity (dyadic (n+1))) =
        q (dyadic n)*q ((dyadic (n+1)-dyadic n)*rationalDensity (dyadic (n+1))) := by
      rw [← ofBase_mul]; ring_nf
    _ ≤ _ := H.trans_eq (by ring)

theorem shellSimple_integral_lower (em : ∀ P : Prop, P ∨ ¬P)
    (hBorel : CutBorelMeasurable (cutDistanceData : DistanceData C C))
    (μ : CutMeasure C) (hLaw : StandardLaw em hBorel μ) (n : ℕ) :
    q ((n : Q)*natReciprocal 4) ≤ cutPi*(shellSimple em hBorel n).integral μ := by
  induction n with
  | zero =>
    rw [Nat.cast_zero,zero_mul]
    change (0 : C) ≤ cutPi*(CutSimpleFunction.const 0).integral μ
    rw [CutSimpleFunction.integral_const,zero_mul,mul_zero]
  | succ n ih =>
    rw [shellSimple,CutSimpleFunction.integral_add,CutSimpleFunction.relationalIndicator_integral,mul_add]
    have H := BracketedReal.add_le_add ih (shell_mass_weight_lower em hBorel μ hLaw n)
    simpa only [Nat.cast_succ,add_mul,one_mul,ofBase_add] using H

theorem first_moment_not_finite (em : ∀ P : Prop, P ∨ ¬P)
    (hBorel : CutBorelMeasurable (cutDistanceData : DistanceData C C))
    (μ : CutMeasure C) (hLaw : StandardLaw em hBorel μ) :
    ¬ HasFiniteValue μ (fun x : C => cutDistanceData.dist 0 x) := by
  rintro ⟨B,hB⟩
  obtain ⟨l,u,hl,hu,_⟩ := (cutPi*B).bracket (by decide : (0 : Q) < 1)
  obtain ⟨n,hn⟩ := Archimedean.arch (u+1) (natReciprocal_pos 4)
  have hn' : u+1 ≤ (n : Q)*natReciprocal 4 := by simpa only [nsmul_eq_mul] using hn
  have H := (ofBase_le_iff.mpr hn').trans ((shellSimple_integral_lower em hBorel μ hLaw n).trans
    (mul_le_mul_of_nonneg_left (hB _ (shellSimple_minorant em hBorel n)) cutPi_positive.nonneg))
  have hU : u+1 ≤ u := ofBase_le_iff.mp (H.trans (le_ofBase_of_not_lower hu))
  exact (not_le_of_gt (lt_add_of_pos_right u (by decide : (0 : Q) < 1))) hU

/-- Any finite admissible radial objective forces a finite first moment,
without a growth-at-infinity assumption on the loss. -/
theorem first_moment_finite_of_admissible_objective (em : ∀ P : Prop, P ∨ ¬P)
    (μ : CutMeasure C) (φ : C → C) (hφ : AdmissibleLoss φ) (z : C)
    (hF : HasFiniteValue μ (fun x => φ (cutDistanceData.dist z x))) :
    HasFiniteValue μ (fun x : C => cutDistanceData.dist 0 x) := by
  let a := reciprocalPositive (φ 1) hφ.positiveAtOne
  have ha : HasPositiveLowerBound a := reciprocalPositive_hasPositiveLowerBound hφ.positiveAtOne
  have ht (t : C) (ht0 : 0 ≤ t) : t ≤ a*φ t+1 := by
    rcases em (1 ≤ t) with h1 | h1
    · have H := mul_le_mul_of_nonneg_left (cutLoss_linear_lower hφ.convex hφ.zero h1) ha.nonneg
      have he : a*(t*φ 1)=t := by
        calc
          _ = (φ 1*a)*t := by ring
          _ = t := by rw [signedMul_reciprocalPositive,one_mul]
      rw [he] at H
      exact H.trans (le_add_of_nonneg_right (ofBase_le_iff.mpr (by decide : (0 : Q) ≤ 1)))
    · have H : t ≤ 1 := FiniteMeasurablePartition.cut_le_of_not_ge h1
      exact H.trans (le_add_of_nonneg_left (mul_nonneg ha.nonneg (hφ.nonnegative t ht0)))
  apply hasFiniteValue_of_affine_domination μ (a := a) (b := cutDistanceData.dist 0 z+1)
    (fun x => hφ.nonnegative _ (cutDistanceData.nonnegative z x))
    ha (BracketedReal.add_nonneg (cutDistanceData.nonnegative 0 z)
      (ofBase_le_iff.mpr (by decide : (0 : Q) ≤ 1))) hF
  intro x
  exact (cutDistanceData.triangle 0 z x).trans
    ((BracketedReal.add_le_add le_rfl (ht _ (cutDistanceData.nonnegative z x))).trans_eq (by ring))

theorem admissible_objective_infinite (em : ∀ P : Prop, P ∨ ¬P)
    (hBorel : CutBorelMeasurable (cutDistanceData : DistanceData C C))
    (μ : CutMeasure C) (hLaw : StandardLaw em hBorel μ)
    (φ : C → C) (hφ : AdmissibleLoss φ) (z : C) :
    radialObjective μ cutDistanceData φ z = univ := by
  apply (lowerIntegral_eq_univ_iff_not_hasFiniteValue em μ _).mpr
  intro hF
  exact first_moment_not_finite em hBorel μ hLaw
    (first_moment_finite_of_admissible_objective em μ φ hφ z hF)

omit [MeasurableSpace C] in
/-- Complete article endpoint on the actual native Borel real line.
The standard Cauchy probability is supplied by its exact density law;
every admissible uncentred objective is proved to be infinite. -/
theorem standardCauchy_all_admissible_objectives_infinite (em : ∀ P : Prop, P ∨ ¬P) :
    letI : MeasurableSpace C := cutBorelSpace cutDistanceData
    ∀ μ : CutMeasure C,
      StandardLaw em (cutBorelSpace_open_measurable cutDistanceData) μ →
      ∀ φ : C → C, AdmissibleLoss φ → ∀ z : C,
        radialObjective μ cutDistanceData φ z=univ := by
  letI : MeasurableSpace C := cutBorelSpace cutDistanceData
  intro μ hμ φ hφ z
  exact admissible_objective_infinite em (cutBorelSpace_open_measurable cutDistanceData) μ hμ φ hφ z

end PhiMeans.ChoiceFree.PHI1.Cauchy
