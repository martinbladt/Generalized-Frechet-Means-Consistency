module

public import PHI1Paper.IncrementExamples
public import PHI1Paper.NonnegativeMomentPower

@[expose] public section

/-! # Literal moment consequences of the concrete increment bounds

The linear and squared instances use the exact centred-envelope definition.
The real-power and Huber families have explicit parameter-supremum envelopes;
their lower integrals are proved finite from the stated reduced moments.
The compactness of the entire parameterized loss families is a separate claim.
-/
namespace PhiMeans.ChoiceFree.PHI1
open Set BracketedReal ExtendedCutIntegral
set_option autoImplicit false
universe u
local notation "C" => CutReal
local notation "Q" => ConstructiveRational
local notation "q" => (ofBase : Q → C)
private local instance : IsOrderedRing C := FiniteMeasurablePartition.cutOrderedRing
private local instance (priority := 2000) : IsOrderedRing Q :=
  BracketedReal.orderedRingOfStrictLinearOrder
private local instance (priority := 2000) : NoMaxOrder Q :=
  ⟨fun a => ⟨a+1,lt_add_of_pos_right a ConstructiveRational.zero_lt_fraction_one⟩⟩

theorem lossSingleton_compact (φ : C → C) : HasLossOpenSubcovers.{u} {φ} := by
  intro I U _ hCover
  obtain ⟨i,hi⟩ := hCover φ (mem_singleton φ)
  refine ⟨[i],?_⟩
  intro θ hθ
  have hEq : θ = φ := mem_singleton_iff.mp hθ
  subst θ
  exact ⟨i,List.mem_cons_self,hi⟩

theorem lossSingleton_admissible (φ : C → C) (hφ : AdmissibleLoss φ) :
    ∀ θ ∈ ({φ} : Set (C → C)), AdmissibleLoss θ := by
  intro θ hθ
  have hEq : θ = φ := mem_singleton_iff.mp hθ
  subst θ
  exact hφ

theorem centeredEnvelope_singleton_eq (em : ∀ P : Prop, P ∨ ¬ P)
    (φ : C → C) (hφ : AdmissibleLoss φ) (R r : C) (hR : 0 ≤ R) (hr : 0 ≤ r) :
    centeredEnvelope em {φ} ⟨φ,mem_singleton φ⟩
      (lossSingleton_admissible φ hφ) (lossSingleton_compact.{u} φ) R r hR hr =
      φ (r+R)-φ r := by
  apply BracketedReal.le_antisymm
  · apply (centeredEnvelope_spec em {φ} ⟨φ,mem_singleton φ⟩
      (lossSingleton_admissible φ hφ) (lossSingleton_compact.{u} φ) R r hR hr).2
    intro θ hθ
    have hEq : θ = φ := mem_singleton_iff.mp hθ
    subst θ
    exact le_rfl
  · exact (centeredEnvelope_spec em {φ} ⟨φ,mem_singleton φ⟩
      (lossSingleton_admissible φ hφ) (lossSingleton_compact.{u} φ) R r hR hr).1 φ (mem_singleton φ)

theorem linear_centeredEnvelope (em : ∀ P : Prop, P ∨ ¬ P)
    (R r : C) (hR : 0 ≤ R) (hr : 0 ≤ r) :
    centeredEnvelope em {linearLoss} ⟨linearLoss,mem_singleton linearLoss⟩
      (lossSingleton_admissible linearLoss linearLoss_admissible)
      (lossSingleton_compact.{u} linearLoss) R r hR hr = R := by
  rw [centeredEnvelope_singleton_eq em linearLoss linearLoss_admissible R r hR hr,linearLoss_increment]

theorem squared_centeredEnvelope (em : ∀ P : Prop, P ∨ ¬ P)
    (R r : C) (hR : 0 ≤ R) (hr : 0 ≤ r) :
    centeredEnvelope em {squaredLoss} ⟨squaredLoss,mem_singleton squaredLoss⟩
      (lossSingleton_admissible squaredLoss squaredLoss_admissible)
      (lossSingleton_compact.{u} squaredLoss) R r hR hr = (R+R)*r+R*R := by
  rw [centeredEnvelope_singleton_eq em squaredLoss squaredLoss_admissible R r hR hr,squaredLoss_increment]

variable {X : Type u} [MeasurableSpace X]

theorem increment_bounded_hasFiniteValue (μ : CutMeasure X) {f : X → C} {B : C}
    (hBound : ∀ y, f y ≤ B) : HasFiniteValue μ f := by
  refine ⟨B*μ.total,fun s hs => ?_⟩
  have H := CutSimpleFunction.integral_mono μ (t := CutSimpleFunction.const B)
    (fun y => (hs y).2.trans (hBound y))
  rwa [CutSimpleFunction.integral_const] at H

/-- Linear loss satisfies the actual centred moment condition without a moment assumption. -/
theorem linear_hasCenteredMoment (em : ∀ P : Prop, P ∨ ¬ P)
    (μ : CutMeasure X) (d : DistanceData C X) (z : X) :
    HasCenteredMoment em μ d {linearLoss} ⟨linearLoss,mem_singleton linearLoss⟩
      (lossSingleton_admissible linearLoss linearLoss_admissible)
      (lossSingleton_compact.{u} linearLoss) z := by
  intro R hR
  apply increment_bounded_hasFiniteValue (B := R) μ
  intro y
  rw [linear_centeredEnvelope]

/-- A first moment suffices for the actual squared-loss centred envelope. -/
theorem squared_hasCenteredMoment_of_firstMoment (em : ∀ P : Prop, P ∨ ¬ P)
    (μ : CutMeasure X) (d : DistanceData C X) (z : X)
    (hMoment : HasFiniteValue μ (fun y => d.dist z y)) :
    HasCenteredMoment em μ d {squaredLoss} ⟨squaredLoss,mem_singleton squaredLoss⟩
      (lossSingleton_admissible squaredLoss squaredLoss_admissible)
      (lossSingleton_compact.{u} squaredLoss) z := by
  intro R hR
  apply hasFiniteValue_of_affine_domination μ (a := R+R) (b := R*R)
    (fun y => d.nonnegative z y)
    (hR.mono (le_add_of_nonneg_right hR.nonneg)) (mul_nonneg hR.nonneg hR.nonneg) hMoment
  intro y
  rw [squared_centeredEnvelope]

/-- The literal Huber-family envelope is integrable for every finite supplied measure. -/
theorem huberIncrementEnvelope_finite (em : ∀ P : Prop, P ∨ ¬ P)
    (μ : CutMeasure X) (d : DistanceData C X) (z : X)
    (lo hi : C) (hInterval : lo ≤ hi) (R : C) (hR : 0 ≤ R) :
    HasFiniteValue μ (fun y => huberIncrementEnvelope em lo hi hInterval R (d.dist z y) hR) :=
  increment_bounded_hasFiniteValue μ (fun y =>
    huberIncrementEnvelope_le em lo hi hInterval R (d.dist z y) hR)

/-- Exact power-family increment supremum over all real exponents in [1,P]. -/
def powerIncrementEnvelope (em : ∀ A : Prop, A ∨ ¬ A) (P : C) (hP : 1 ≤ P)
    (R r : C) (hR : HasPositiveLowerBound R) (hr : 0 ≤ r) : C :=
  cutSupOfBoundedEM em
    (fun v => ∃ p : {p : C // 1 ≤ p}, p.1 ≤ P ∧
      v = cutNonnegativePower p.1 p.2 (r+R)-cutNonnegativePower p.1 p.2 r)
    (by exact ⟨_,⟨1,le_rfl⟩,hP,rfl⟩)
    (by refine ⟨R*P*(1+(cutPower ⟨r+R,hR.mono (le_add_of_nonneg_left hr)⟩ (P-1)).1),?_⟩
        rintro v ⟨p,hp,rfl⟩
        exact powerFamily_increment_le p.2 hp hr hR)

theorem powerIncrementEnvelope_spec (em : ∀ A : Prop, A ∨ ¬ A) (P : C) (hP : 1 ≤ P)
    (R r : C) (hR : HasPositiveLowerBound R) (hr : 0 ≤ r) :
    IsLUB {v | ∃ p : {p : C // 1 ≤ p}, p.1 ≤ P ∧
      v = cutNonnegativePower p.1 p.2 (r+R)-cutNonnegativePower p.1 p.2 r}
      (powerIncrementEnvelope em P hP R r hR hr) :=
  cutSupOfBoundedEM_spec em _ _ _

theorem powerIncrementEnvelope_le (em : ∀ A : Prop, A ∨ ¬ A) (P : C) (hP : 1 ≤ P)
    (R r : C) (hR : HasPositiveLowerBound R) (hr : 0 ≤ r) :
    powerIncrementEnvelope em P hP R r hR hr ≤
      R*P*(1+(cutPower ⟨r+R,hR.mono (le_add_of_nonneg_left hr)⟩ (P-1)).1) := by
  apply (powerIncrementEnvelope_spec em P hP R r hR hr).2
  rintro v ⟨p,hp,rfl⟩
  exact powerFamily_increment_le p.2 hp hr hR

/-- A finite moment of order P-1 suffices for the actual power-family
increment envelope, for every real P>1, including 1<P<2. -/
theorem powerIncrementEnvelope_finite_of_moment (em : ∀ A : Prop, A ∨ ¬ A)
    (μ : CutMeasure X) (d : DistanceData C X) (z : X) (P : C)
    (hP : HasPositiveLowerBound (P-1))
    (hMoment : HasFiniteValue μ (fun y => momentPower em (P-1) hP (d.dist z y)))
    (R : C) (hR : HasPositiveLowerBound R) :
    HasFiniteValue μ (fun y => powerIncrementEnvelope em P (sub_nonneg.mp hP.nonneg)
      R (d.dist z y) hR (d.nonnegative z y)) := by
  have hP1 : 1 ≤ P := sub_nonneg.mp hP.nonneg
  have hp : HasPositiveLowerBound P := momentPower_one_positive.mono hP1
  let a : C := R*P
  let k : PositiveCut := cutPower ⟨1+1,momentPower_two_positive⟩ (P-1)
  let c : PositiveCut := cutPower
    ⟨(1+1)*R,hasPositiveLowerBound_mul momentPower_two_positive hR⟩ (P-1)
  have ha : HasPositiveLowerBound a := hasPositiveLowerBound_mul hR hp
  apply hasFiniteValue_of_affine_domination μ (a := a*k.1) (b := a*(1+c.1))
    (fun y => momentPower_nonnegative em (P-1) hP (d.dist z y))
    (hasPositiveLowerBound_mul ha k.2)
    (mul_nonneg ha.nonneg (_root_.add_nonneg momentPower_one_positive.nonneg c.2.nonneg)) hMoment
  intro y
  have H := shiftedPower_le_affine_momentPower em (P-1) hP (d.nonnegative z y) hR
  exact (powerIncrementEnvelope_le em P hP1 R (d.dist z y) hR (d.nonnegative z y)).trans
    ((mul_le_mul_of_nonneg_left (BracketedReal.add_le_add (le_rfl : (1 : C) ≤ 1) H) ha.nonneg).trans_eq
      (by dsimp only [a,k,c]; ring))

end PhiMeans.ChoiceFree.PHI1
