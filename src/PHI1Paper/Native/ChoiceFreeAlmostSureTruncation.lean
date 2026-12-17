module

public import PHI1Paper.Native.ChoiceFreeAlmostSureDyadicAverages
public import PHI1Paper.Native.ChoiceFreeTruncatedIntegral
@[expose] public section

/-! # Removing the diagonal truncations from an almost-sure limit -/

open Set

namespace PhiMeans.ChoiceFree

open BracketedReal

variable {X Ω : Type*} [MeasurableSpace X] [MeasurableSpace Ω]

/-- Diagonal integer truncation of the observations before sampling averages. -/
def truncatedCutSamples (f : X → CutReal) (T : ℕ → Ω → X)
    (dE : ∀ k x, Decidable (x ∈ integerTruncationEvent f k)) : ℕ → Ω → CutReal :=
  fun k ω => integerTruncation f k dE (T k ω)

/-- Deterministic target for a sum of independent, individually truncated draws
from one integrable distribution. -/
def truncatedCutExpectedAverage {μ : CutMeasure X} {f : X → CutReal}
    (A : SimpleL1Representation μ f)
    (hE : ∀ k, MeasurableSet (integerTruncationEvent f k))
    (dE : ∀ k x, Decidable (x ∈ integerTruncationEvent f k)) : ℕ → CutReal :=
  cutAverage (fun k => (A.integerTruncate k hE dE).integral)

theorem truncatedCutExpectedAverage_converges {μ : CutMeasure X} {f : X → CutReal}
    (A : SimpleL1Representation μ f)
    (hE : ∀ k, MeasurableSet (integerTruncationEvent f k))
    (dE : ∀ k x, Decidable (x ∈ integerTruncationEvent f k)) :
    CutConvergesTo (truncatedCutExpectedAverage A hE dE) A.integral :=
  CutConvergesTo.cutAverage (A.integral_integerTruncate_converges hE dE)

/-- The exceptional set for the integrable strong law. It depends only on the represented
marginal, the sample maps and the integer truncations. -/
def cutStrongLawBadSet {μ : CutMeasure X} {f : X → CutReal}
    (A : SimpleL1Representation μ f) (T : ℕ → Ω → X)
    (hE : ∀ k, MeasurableSet (integerTruncationEvent f k))
    (dE : ∀ k x, Decidable (x ∈ integerTruncationEvent f k)) : Set Ω :=
  cutDyadicBadSet (truncatedCutSamples f T dE) (truncatedCutExpectedAverage A hE dE) ∪
    infinitelyOftenEvent (fun k => (T k) ⁻¹' integerTruncationEvent f k)

theorem measurableSet_cutStrongLawBadSet {μ : CutMeasure X} {f : X → CutReal}
    (A : SimpleL1Representation μ f) (T : ℕ → Ω → X) (hT : ∀ k, Measurable (T k))
    (hE : ∀ k, MeasurableSet (integerTruncationEvent f k))
    (dE : ∀ k x, Decidable (x ∈ integerTruncationEvent f k))
    (decideEvent : ∀ s : Set Ω, MeasurableSet s → ∀ ω : Ω, Decidable (ω ∈ s))
    (hmeas : ∀ s j k, MeasurableSet (dyadicAverageDeviation
      (truncatedCutSamples f T dE) (truncatedCutExpectedAverage A hE dE) (natReciprocal s) j k)) :
    MeasurableSet (cutStrongLawBadSet A T hE dE) :=
  measurableSet_union (measurableSet_cutDyadicBadSet _ _ hmeas decideEvent)
    (measurableSet_infinitelyOftenEvent (fun k => hT k (hE k)) decideEvent)

/-- The canonical strong-law exceptional set is null under the truncated dyadic tail bounds. -/
theorem cutAverage_almostSure_converges_of_truncated_dyadic_tails_on_compl
    {μ : CutMeasure X} (ν : CutMeasure Ω) {f : X → CutReal} (A : SimpleL1Representation μ f)
    (hf : ∀ x, 0 ≤ f x) (T : ℕ → Ω → X) (hT : ∀ k, Measurable (T k))
    (hMap : ∀ k, ν.map (T k) (hT k) = μ)
    (hE : ∀ k, MeasurableSet (integerTruncationEvent f k))
    (dE : ∀ k x, Decidable (x ∈ integerTruncationEvent f k))
    (decideEvent : ∀ s : Set Ω, MeasurableSet s → ∀ ω : Ω, Decidable (ω ∈ s))
    (hmeas : ∀ s j k, MeasurableSet (dyadicAverageDeviation
      (truncatedCutSamples f T dE) (truncatedCutExpectedAverage A hE dE) (natReciprocal s) j k))
    (htails : ∀ s j (ε : ConstructiveRational), 0 < ε →
      ∃ N : ℕ, ∀ n : ℕ, partialSum (fun k => ν.value (dyadicAverageDeviation
        (truncatedCutSamples f T dE) (truncatedCutExpectedAverage A hE dE) (natReciprocal s) j (N + k))
        (hmeas s j (N + k))) n ≤ ofBase ε) :
    ν.value (cutStrongLawBadSet A T hE dE) (measurableSet_cutStrongLawBadSet A T hT hE dE decideEvent hmeas) = 0 ∧
      ∀ ω ∉ cutStrongLawBadSet A T hE dE, CutConvergesTo (cutAverage (fun i => f (T i ω))) A.integral := by
  have hnon (k : ℕ) (ω : Ω) : 0 ≤ truncatedCutSamples f T dE k ω := by
    change 0 ≤ integerTruncation f k dE (T k ω)
    cases dE k (T k ω) with
    | isTrue h => rw [integerTruncation_of_mem f k dE h]
    | isFalse h =>
      rw [integerTruncation_of_not_mem f k dE h]
      exact hf _
  let badD := cutDyadicBadSet (truncatedCutSamples f T dE) (truncatedCutExpectedAverage A hE dE)
  have hbadD : MeasurableSet badD := measurableSet_cutDyadicBadSet _ _ hmeas decideEvent
  obtain ⟨hzeroD, hconv⟩ := cutAverage_almostSure_converges_of_dyadic_tails_on_compl
    ν (truncatedCutSamples f T dE) hnon (truncatedCutExpectedAverage A hE dE)
    (A.integral_nonneg hf) (truncatedCutExpectedAverage_converges A hE dE) hmeas decideEvent htails
  let E k := (T k) ⁻¹' integerTruncationEvent f k
  have hpre (k : ℕ) : MeasurableSet (E k) := hT k (hE k)
  let badT := infinitelyOftenEvent E
  have hbadT : MeasurableSet badT := measurableSet_infinitelyOftenEvent hpre decideEvent
  have hzeroT : ν.value badT hbadT = 0 :=
    diagonal_integerTruncation_infinitelyOften_null A T hT hMap hE dE decideEvent
  refine ⟨?_, ?_⟩
  · have h := value_union_le_add ν hbadD hbadT (decideEvent badD hbadD) (decideEvent badT hbadT)
    rw [hzeroD, hzeroT, BracketedReal.zero_add] at h
    exact BracketedReal.le_antisymm h (ν.nonnegative _ _)
  · intro ω hω
    have hωD : ω ∉ badD := fun h => hω (Or.inl h)
    have hωT : ω ∉ badT := fun h => hω (Or.inr h)
    apply cutAverage_converges_of_eventually_eq _ (hconv ω hωD)
    obtain ⟨N, hN⟩ := eventually_not_mem_of_not_mem_infinitelyOftenEvent hpre decideEvent hωT
    exact ⟨N, fun k hk => (integerTruncation_of_not_mem f k dE (hN k hk)).symm⟩

/-- For identically distributed nonnegative integrable samples, controlling
the deviation probabilities of their diagonal truncations on the dyadic
subsequences suffices for the strong law on the original samples. -/
theorem cutAverage_almostSure_converges_of_truncated_dyadic_tails
    {μ : CutMeasure X} (ν : CutMeasure Ω) {f : X → CutReal} (A : SimpleL1Representation μ f)
    (hf : ∀ x, 0 ≤ f x) (T : ℕ → Ω → X) (hT : ∀ k, Measurable (T k))
    (hMap : ∀ k, ν.map (T k) (hT k) = μ)
    (hE : ∀ k, MeasurableSet (integerTruncationEvent f k))
    (dE : ∀ k x, Decidable (x ∈ integerTruncationEvent f k))
    (decideEvent : ∀ s : Set Ω, MeasurableSet s → ∀ ω : Ω, Decidable (ω ∈ s))
    (hmeas : ∀ s j k, MeasurableSet (dyadicAverageDeviation
      (truncatedCutSamples f T dE) (truncatedCutExpectedAverage A hE dE) (natReciprocal s) j k))
    (htails : ∀ s j (ε : ConstructiveRational), 0 < ε →
      ∃ N : ℕ, ∀ n : ℕ, partialSum (fun k => ν.value (dyadicAverageDeviation
        (truncatedCutSamples f T dE) (truncatedCutExpectedAverage A hE dE) (natReciprocal s) j (N + k))
        (hmeas s j (N + k))) n ≤ ofBase ε) :
    ∃ (bad : Set Ω) (hbad : MeasurableSet bad), ν.value bad hbad = 0 ∧
      ∀ ω ∉ bad, CutConvergesTo (cutAverage (fun i => f (T i ω))) A.integral :=
  ⟨cutStrongLawBadSet A T hE dE, measurableSet_cutStrongLawBadSet A T hT hE dE decideEvent hmeas,
    cutAverage_almostSure_converges_of_truncated_dyadic_tails_on_compl
      ν A hf T hT hMap hE dE decideEvent hmeas htails⟩

end PhiMeans.ChoiceFree
