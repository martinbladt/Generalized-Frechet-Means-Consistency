module

public import PHI1Paper.Native.ChoiceFreeCutRelationalQuantization
public import PHI1Paper.Native.ChoiceFreeCutPositiveIntegralSymmetry
@[expose] public section

/-! # Positive integration on all represented L¹ observables

Candidate continuation (not kernel checked). The value of the functional
is a uniquely characterized cut; no approximation witness is selected.
-/
namespace PhiMeans.ChoiceFree

open Set BracketedReal

local notation "C" => CutReal
local notation "Q" => ConstructiveRational
private local instance : IsOrderedRing C := FiniteMeasurablePartition.cutOrderedRing

variable {X : Type*} [MeasurableSpace X]

/-- The domain records existence of a representation, not a chosen representation. -/
def representedCutL1Domain (μ : CutMeasure X) : Submodule C (X → C) where
  carrier := {f | Nonempty (SimpleL1Representation μ f)}
  zero_mem' := ⟨(UniformSimpleApproximation.const 0).toSimpleL1Representation μ⟩
  add_mem' := by
    intro f g hf hg
    obtain ⟨A⟩ := hf
    obtain ⟨B⟩ := hg
    exact ⟨A.add B⟩
  smul_mem' := by
    intro c f hf
    obtain ⟨A⟩ := hf
    exact ⟨A.smul c⟩

/-- Define the value by the union of lower predicates of its uniquely determined integrals. -/
def representedCutL1Value (μ : CutMeasure X) (f : X → C)
    (hf : Nonempty (SimpleL1Representation μ f)) : C :=
  cutOfUniqueValue (fun I => ∃ A : SimpleL1Representation μ f, A.integral = I)
    (SimpleL1Representation.existsUnique_integral hf)

theorem representedCutL1Value_eq (μ : CutMeasure X) {f : X → C}
    (hf : Nonempty (SimpleL1Representation μ f)) (A : SimpleL1Representation μ f) :
    representedCutL1Value μ f hf = A.integral :=
  cutOfUniqueValue_eq _ _ ⟨A,rfl⟩

/-- Positive linear functional assembled from the existing representation and uniqueness results. -/
def representedCutPositiveIntegral (μ : CutMeasure X) : CutPositiveIntegral X where
  domain := representedCutL1Domain μ
  integral := {
    toFun := fun f => representedCutL1Value μ f.1 f.2
    map_add' := by
      intro f g
      obtain ⟨A⟩ := (show Nonempty (SimpleL1Representation μ f.1) from f.2)
      obtain ⟨B⟩ := (show Nonempty (SimpleL1Representation μ g.1) from g.2)
      change representedCutL1Value μ (fun x => f.1 x + g.1 x) ⟨A.add B⟩ =
        representedCutL1Value μ f.1 ⟨A⟩ + representedCutL1Value μ g.1 ⟨B⟩
      rw [representedCutL1Value_eq μ _ (A.add B),representedCutL1Value_eq μ _ A,
        representedCutL1Value_eq μ _ B,SimpleL1Representation.integral_add]
    map_smul' := by
      intro c f
      obtain ⟨A⟩ := (show Nonempty (SimpleL1Representation μ f.1) from f.2)
      change representedCutL1Value μ (fun x => c*f.1 x) ⟨A.smul c⟩ =
        c * representedCutL1Value μ f.1 ⟨A⟩
      rw [representedCutL1Value_eq μ _ (A.smul c),representedCutL1Value_eq μ _ A,
        SimpleL1Representation.integral_smul] }
  integral_mono := by
    intro f g h
    obtain ⟨A⟩ := (show Nonempty (SimpleL1Representation μ f.1) from f.2)
    obtain ⟨B⟩ := (show Nonempty (SimpleL1Representation μ g.1) from g.2)
    change representedCutL1Value μ f.1 ⟨A⟩ ≤ representedCutL1Value μ g.1 ⟨B⟩
    rw [representedCutL1Value_eq μ _ A,representedCutL1Value_eq μ _ B]
    exact A.integral_mono B h

theorem representedCutPositiveIntegral_integrable_iff (μ : CutMeasure X) (f : X → C) :
    (representedCutPositiveIntegral μ).Integrable f ↔ Nonempty (SimpleL1Representation μ f) := Iff.rfl

theorem representedCutPositiveIntegral_value (μ : CutMeasure X) {f : X → C}
    (hf : (representedCutPositiveIntegral μ).Integrable f) (A : SimpleL1Representation μ f) :
    (representedCutPositiveIntegral μ).value f hf = A.integral :=
  representedCutL1Value_eq μ hf A

/-- A supplied measure-preserving map preserves this functional on the entire represented domain. -/
theorem representedCutPositiveIntegral_preserves (μ : CutMeasure X) (T : X → X)
    (hT : Measurable T) (hMap : μ.map T hT = μ) :
    (representedCutPositiveIntegral μ).Preserves T := by
  refine ⟨?_,?_⟩
  · intro f hf
    obtain ⟨A⟩ := (representedCutPositiveIntegral_integrable_iff μ f).mp hf
    obtain ⟨B,hB⟩ := A.integral_measurePreserving hT hMap
    exact (representedCutPositiveIntegral_integrable_iff μ (fun x => f (T x))).mpr ⟨B⟩
  · intro f hf
    obtain ⟨A⟩ := (representedCutPositiveIntegral_integrable_iff μ f).mp hf
    obtain ⟨B,hB⟩ := A.integral_measurePreserving hT hMap
    exact (representedCutPositiveIntegral_value μ _ B).trans
      (hB.trans (representedCutPositiveIntegral_value μ _ A).symm)

/-- The actual integral of a relationally realized indicator is its event mass. -/
theorem representedCutPositiveIntegral_indicator_value (em : ∀ P : Prop, P ∨ ¬ P)
    (μ : CutMeasure X) (E : Set X) (hE : MeasurableSet E) (c : C)
    (hI : (representedCutPositiveIntegral μ).Integrable
      (CutSimpleFunction.relationalIndicator em E hE c).toFun) :
    (representedCutPositiveIntegral μ).value _ hI = c*μ.value E hE := by
  let S := CutSimpleFunction.relationalIndicator em E hE c
  let A := (UniformSimpleApproximation.ofSimple S).toSimpleL1Representation μ
  rw [representedCutPositiveIntegral_value μ _ A,
    UniformSimpleApproximation.integral_toSimpleL1Representation,
    UniformSimpleApproximation.integral_ofSimple]
  exact CutSimpleFunction.relationalIndicator_integral em μ E hE c

/-- Measurable, positively massive rational closed balls supply the strict local tests.
Full support gives the mass hypothesis as soon as the indicated balls are measurable. -/
theorem representedCutPositiveIntegral_localTests (em : ∀ P : Prop, P ∨ ¬ P)
    (μ : CutMeasure X) (d : DistanceData C X) (p : X)
    (hBall : ∀ r : Q, MeasurableSet {x | d.dist x p ≤ ofBase r})
    (hMass : ∀ r : Q, 0 < r →
      HasPositiveLowerBound (μ.value {x | d.dist x p ≤ ofBase r} (hBall r))) :
    (representedCutPositiveIntegral μ).HasPositiveLocalTests d p := by
  intro r hr
  let E : Set X := {x | d.dist x p ≤ ofBase r}
  let S := CutSimpleFunction.relationalIndicator em E (hBall r) 1
  let A := (UniformSimpleApproximation.ofSimple S).toSimpleL1Representation μ
  have hA : (representedCutPositiveIntegral μ).Integrable S.toFun := ⟨A⟩
  refine ⟨S.toFun,hA,?_,?_,?_⟩
  · intro x
    rcases em (x ∈ E) with hx | hx
    · rw [CutSimpleFunction.relationalIndicator_mem em E (hBall r) 1 hx]
    · rw [CutSimpleFunction.relationalIndicator_not_mem em E (hBall r) 1 hx]
      exact ofBase_le_iff.mpr (by decide : (0 : Q) ≤ 1)
  · intro x hx
    rw [CutSimpleFunction.relationalIndicator_not_mem em E (hBall r) 1 hx]
  · rw [representedCutPositiveIntegral_indicator_value em μ E (hBall r) 1 hA,one_mul]
    exact hMass r hr

end PhiMeans.ChoiceFree
