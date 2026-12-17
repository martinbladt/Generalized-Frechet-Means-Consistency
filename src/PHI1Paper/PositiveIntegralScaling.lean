module

public import PHI1Paper.FiniteIntegralCore
public import PHI1ACFree.Native.ChoiceFreeCutPowerLoss

@[expose] public section

/-! # Positive multiplication of actual finite and extended lower integrals -/
namespace PhiMeans.ChoiceFree.ExtendedCutIntegral
open Set BracketedReal
set_option autoImplicit false
local notation "C" => CutReal
local notation "Q" => ConstructiveRational
local notation "q" => (ofBase : Q → C)
private local instance : IsOrderedRing C := FiniteMeasurablePartition.cutOrderedRing
private local instance (priority := 2000) : IsOrderedRing Q :=
  BracketedReal.orderedRingOfStrictLinearOrder
private local instance (priority := 2000) : NoMaxOrder Q :=
  ⟨fun a => ⟨a+1,lt_add_of_pos_right a ConstructiveRational.zero_lt_fraction_one⟩⟩
variable {X : Type*} [MeasurableSpace X]

theorem positive_inverse_mul (a : PositiveCut) (x : C) :
    reciprocalPositive a.1 a.2*(a.1*x)=x := by
  calc
    _ = (a.1*reciprocalPositive a.1 a.2)*x := by ring
    _ = x := by rw [signedMul_reciprocalPositive,one_mul]

theorem hasFiniteValue_positive_mul (μ : CutMeasure X) (a : PositiveCut)
    {f : X → C} (hf : ∀ x, 0 ≤ f x) :
    HasFiniteValue μ (fun x => a.1*f x) ↔ HasFiniteValue μ f := by
  constructor
  · intro h
    apply hasFiniteValue_of_affine_domination μ (fun x => mul_nonneg a.2.nonneg (hf x))
      (reciprocalPositive_hasPositiveLowerBound a.2) (le_rfl : (0 : C) ≤ 0) h
    intro x
    rw [positive_inverse_mul,_root_.add_zero]
  · intro h
    apply hasFiniteValue_of_affine_domination μ hf a.2 (le_rfl : (0 : C) ≤ 0) h
    intro x
    rw [_root_.add_zero]

theorem finiteValue_positive_mul (em : ∀ P : Prop, P ∨ ¬ P) (μ : CutMeasure X)
    (a : PositiveCut) {f : X → C} (hf : ∀ x, 0 ≤ f x) (hF : HasFiniteValue μ f) :
    finiteValue em μ (fun x => a.1*f x) (fun x => mul_nonneg a.2.nonneg (hf x))
      ((hasFiniteValue_positive_mul μ a hf).mpr hF) = a.1*finiteValue em μ f hf hF := by
  let hA := (hasFiniteValue_positive_mul μ a hf).mpr hF
  have hAf := fun x => mul_nonneg a.2.nonneg (hf x)
  apply BracketedReal.le_antisymm
  · have H := finiteValue_le_affine em μ hf hAf hF hA a.2 (le_rfl : (0 : C) ≤ 0)
      (fun x => by rw [_root_.add_zero])
    simpa only [zero_mul,_root_.add_zero] using H
  · have H := finiteValue_le_affine em μ hAf hf hA hF
      (reciprocalPositive_hasPositiveLowerBound a.2) (le_rfl : (0 : C) ≤ 0)
      (fun x => by rw [positive_inverse_mul,_root_.add_zero])
    rw [zero_mul,_root_.add_zero] at H
    exact (mul_le_mul_of_nonneg_left H a.2.nonneg).trans_eq (by
      rw [← mul_assoc,signedMul_reciprocalPositive,one_mul])

/-- Positive multiplication on an extended lower cut. Its finite lower
cuts are scaled in the ordinary way and the infinite cut stays infinite. -/
def positiveScaleLower (a : PositiveCut) (I : Set Q) : Set Q :=
  {r | ∃ s : C, {t : Q | s.lower t} ⊆ I ∧ (a.1*s).lower r}

theorem positiveScaleLower_mono (a : PositiveCut) {I J : Set Q} (h : I ⊆ J) :
    positiveScaleLower a I ⊆ positiveScaleLower a J := by
  rintro r ⟨s,hs,hr⟩
  exact ⟨s,fun t ht => h (hs ht),hr⟩

theorem positiveScaleLower_finite (a : PositiveCut) (x : C) :
    positiveScaleLower a {r : Q | x.lower r} = {r : Q | (a.1*x).lower r} := by
  ext r
  constructor
  · rintro ⟨s,hs,hr⟩
    have hSX : s ≤ x := hs
    exact (mul_le_mul_of_nonneg_left hSX a.2.nonneg) r hr
  · intro hr
    exact ⟨x,fun _ h => h,hr⟩

theorem positiveScaleLower_infinite (a : PositiveCut) : positiveScaleLower a univ = univ := by
  apply Set.eq_univ_of_forall
  intro r
  let s := cutRatio (q (r+1)) a.1 a.2
  refine ⟨s,fun _ _ => trivial,?_⟩
  have hMul : a.1*s=q (r+1) := (_root_.mul_comm _ _).trans (cutRatio_mul_cancel _ _ a.2)
  rw [hMul]
  exact lt_add_of_pos_right r ConstructiveRational.zero_lt_fraction_one

/-- Homogeneity of the actual nonnegative integral, including its infinite case. -/
theorem lowerIntegral_positive_mul (em : ∀ P : Prop, P ∨ ¬ P) (μ : CutMeasure X)
    (a : PositiveCut) {f : X → C} (hf : ∀ x, 0 ≤ f x) :
    lowerIntegral μ (fun x => a.1*f x) = positiveScaleLower a (lowerIntegral μ f) := by
  rcases em (HasFiniteValue μ f) with hF | hF
  · rw [finiteValue_lower em μ (fun x => mul_nonneg a.2.nonneg (hf x))
      ((hasFiniteValue_positive_mul μ a hf).mpr hF),finiteValue_positive_mul,
      finiteValue_lower em μ hf hF,positiveScaleLower_finite]
  · have hA : ¬ HasFiniteValue μ (fun x => a.1*f x) :=
      fun h => hF ((hasFiniteValue_positive_mul μ a hf).mp h)
    rw [(lowerIntegral_eq_univ_iff_not_hasFiniteValue em μ _).mpr hA,
      (lowerIntegral_eq_univ_iff_not_hasFiniteValue em μ _).mpr hF,
      positiveScaleLower_infinite]

theorem lowerIntegral_positive_mul_order_iff (em : ∀ P : Prop, P ∨ ¬ P) (μ : CutMeasure X)
    (a : PositiveCut) {f g : X → C} (hf : ∀ x, 0 ≤ f x) (hg : ∀ x, 0 ≤ g x) :
    lowerIntegral μ (fun x => a.1*f x) ⊆ lowerIntegral μ (fun x => a.1*g x) ↔
      lowerIntegral μ f ⊆ lowerIntegral μ g := by
  constructor
  · intro h
    let b : PositiveCut := ⟨reciprocalPositive a.1 a.2,reciprocalPositive_hasPositiveLowerBound a.2⟩
    have H := positiveScaleLower_mono b h
    rw [← lowerIntegral_positive_mul em μ b (fun x => mul_nonneg a.2.nonneg (hf x)),
      ← lowerIntegral_positive_mul em μ b (fun x => mul_nonneg a.2.nonneg (hg x))] at H
    have hF : (fun x => b.1*(a.1*f x))=f := funext (fun x => positive_inverse_mul a (f x))
    have hG : (fun x => b.1*(a.1*g x))=g := funext (fun x => positive_inverse_mul a (g x))
    rwa [hF,hG] at H
  · intro h
    rw [lowerIntegral_positive_mul em μ a hf,lowerIntegral_positive_mul em μ a hg]
    exact positiveScaleLower_mono a h

end PhiMeans.ChoiceFree.ExtendedCutIntegral
