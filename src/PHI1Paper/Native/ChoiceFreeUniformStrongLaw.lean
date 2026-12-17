module

public import PHI1Paper.Native.ChoiceFreeIntegrableStrongLaw
@[expose] public section

/-! # Uniform strong laws from integrable brackets -/

open Set

namespace PhiMeans.ChoiceFree

open BracketedReal

variable {X Θ : Type*} [MeasurableSpace X] {μ : CutMeasure X}

/-- Every accuracy admits a finite cover by pointwise brackets whose mean
width is at most that accuracy. The endpoints have a fixed countable index. -/
def HasFiniteCutIntegralBrackets {f : Θ → X → CutReal} (active : Set Θ)
    {g : ℕ → X → CutReal} (G : ∀ i, SimpleL1Representation μ (g i)) : Prop :=
  ∀ ε : ConstructiveRational, 0 < ε → ∃ L : List (ℕ × ℕ), ∀ θ ∈ active,
    ∃ p ∈ L, (∀ x, g p.1 x ≤ f θ x ∧ f θ x ≤ g p.2 x) ∧
      (G p.2).integral ≤ (G p.1).integral + ofBase ε

/-- A sample path on which every bracket endpoint obeys the strong law has
uniform convergence of all the bracketed averages. -/
theorem uniform_cutAverage_limit_of_integrable_brackets
    {f : Θ → X → CutReal} (A : ∀ θ, SimpleL1Representation μ (f θ))
    {g : ℕ → X → CutReal} (G : ∀ i, SimpleL1Representation μ (g i))
    {active : Set Θ} (hbrackets : HasFiniteCutIntegralBrackets (f := f) active G)
    (x : ℕ → X) (hpoint : ∀ i, CutConvergesTo (cutAverage (fun n => g i (x n))) (G i).integral) :
    CutUniformConvergenceOn active (fun n θ => cutAverage (fun j => f θ (x j)) n)
      (fun θ => (A θ).integral) := by
  apply uniform_cut_limit_of_bracket_limits (test := fun n i => cutAverage (fun j => g i (x j)) n)
    (target := fun i => (G i).integral) _ hpoint
  intro ε hε
  obtain ⟨L, hL⟩ := hbrackets ε hε
  refine ⟨L, fun θ hθ => ?_⟩
  obtain ⟨p, hp, hpointwise, hwidth⟩ := hL θ hθ
  exact ⟨p, hp, (G p.1).integral_mono (A θ) (fun y => (hpointwise y).1),
    (A θ).integral_mono (G p.2) (fun y => (hpointwise y).2), hwidth,
    fun n => ⟨cutAverage_mono (fun j => (hpointwise (x j)).1) n,
      cutAverage_mono (fun j => (hpointwise (x j)).2) n⟩⟩

private local instance : IsOrderedRing CutReal := FiniteMeasurablePartition.cutOrderedRing

/-- Uniform almost-sure convergence for an integrable class with finite
brackets of arbitrarily small integral width and nonnegative bracket endpoints.
The samples are pairwise independent and identically distributed. -/
theorem uniform_cutAverage_almostSure_converges_of_integrable_brackets
    {Ω : Type*} [MeasurableSpace Ω] (ν : CutMeasure Ω) (hprob : μ.total = 1)
    {f : Θ → X → CutReal} (A : ∀ θ, SimpleL1Representation μ (f θ))
    {g : ℕ → X → CutReal} (G : ∀ i, SimpleL1Representation μ (g i))
    {active : Set Θ} (hbrackets : HasFiniteCutIntegralBrackets (f := f) active G)
    (hg : ∀ i x, 0 ≤ g i x) (T : ℕ → Ω → X) (hT : ∀ k, Measurable (T k))
    (hMap : ∀ k, ν.map (T k) (hT k) = μ)
    (hind : ∀ i j, i ≠ j → CutEventIndependent ν (hT i) (hT j))
    (hE : ∀ i k, MeasurableSet (integerTruncationEvent (g i) k))
    (dE : ∀ i k x, Decidable (x ∈ integerTruncationEvent (g i) k))
    (decideEvent : ∀ s : Set Ω, MeasurableSet s → ∀ ω, Decidable (ω ∈ s))
    (hmeas : ∀ i s j k, MeasurableSet (dyadicAverageDeviation
      (truncatedCutSamples (g i) T (dE i)) (truncatedCutExpectedAverage (G i) (hE i) (dE i))
      (natReciprocal s) j k)) :
    ∃ (bad : Set Ω) (hbad : MeasurableSet bad), ν.value bad hbad = 0 ∧
      ∀ ω ∉ bad, CutUniformConvergenceOn active
        (fun n θ => cutAverage (fun j => f θ (T j ω)) n) (fun θ => (A θ).integral) := by
  let E i := cutStrongLawBadSet (G i) T (hE i) (dE i)
  have hbad (i : ℕ) : MeasurableSet (E i) :=
    measurableSet_cutStrongLawBadSet (G i) T hT (hE i) (dE i) decideEvent (hmeas i)
  have hpoint (i : ℕ) := cutAverage_almostSure_converges_of_pairwiseIndependent_integrable_on_compl
    ν (G i) hprob (hg i) T hT hMap hind (hE i) (dE i) decideEvent (hmeas i)
  refine ⟨⋃ i, E i, MeasurableSpace.measurableSet_iUnion _ _ hbad,
    ν.value_iUnion_eq_zero E hbad (fun i => decideEvent (E i) (hbad i))
      (fun i => (hpoint i).1), ?_⟩
  intro ω hω
  exact uniform_cutAverage_limit_of_integrable_brackets A G hbrackets (fun n => T n ω)
    (fun i => (hpoint i).2 ω (fun hi => hω (mem_iUnion.mpr ⟨i, hi⟩)))

end PhiMeans.ChoiceFree
