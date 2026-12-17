module

public import PHI1ACFree.Native.ChoiceFreeMeasureLimits
public import PHI1ACFree.Native.ChoiceFreeSimpleIntegralBounds
public import PHI1Paper.Native.ChoiceFreeSquareAverages
public import PHI1ACFree.Native.ChoiceFreeSummableBounds
public import PHI1ACFree.Native.ChoiceFreeUniformConvergence
@[expose] public section

/-! # Almost-sure convergence from bounds at square sample sizes -/

open Set

namespace PhiMeans.ChoiceFree

open BracketedReal

variable {Ω : Type*}

/-- The absolute deviation is at least the tolerance at a square sample size. -/
def squareDeviation (f : ℕ → Ω → CutReal) (center : CutReal)
    (ε : ConstructiveRational) (k : ℕ) : Set Ω :=
  {ω | ofBase ε ≤ cutAbs (cutAverage (fun i => f i ω) ((k + 1) * (k + 1)) - center)}

private theorem square_window_of_not_mem {f : ℕ → Ω → CutReal} {center : CutReal}
    {ε : ConstructiveRational} {k : ℕ} {ω : Ω}
    (h : ω ∉ squareDeviation f center ε k) :
    cutAverage (fun i => f i ω) ((k + 1) * (k + 1)) ≤ center + ofBase ε ∧
      center ≤ cutAverage (fun i => f i ω) ((k + 1) * (k + 1)) + ofBase ε := by
  let a := cutAverage (fun i => f i ω) ((k + 1) * (k + 1))
  have hdist : cutAbs (a - center) ≤ ofBase ε :=
    FiniteMeasurablePartition.cut_le_of_not_ge h
  have h₁ : a - center ≤ ofBase ε := (le_cutAbs _).trans hdist
  have h₂ : center - a ≤ ofBase ε := by
    have hr := le_cutAbs (-(a - center))
    rw [cutAbs_neg, neg_sub] at hr
    exact hr.trans hdist
  constructor
  · have hh := BracketedReal.add_le_add (BracketedReal.le_refl center) h₁
    rw [show center + (a - center) = a by abel] at hh
    exact hh
  · have hh := BracketedReal.add_le_add (BracketedReal.le_refl a) h₂
    rw [show a + (center - a) = center by abel] at hh
    exact hh

/-- Summable probabilities of deviations at square sample sizes give almost-sure convergence
at every sample size for nonnegative observations. The hypothesis on event membership applies
to the measurable events used by the first Borel–Cantelli argument. -/
theorem cutAverage_almostSure_converges_of_square_tails [MeasurableSpace Ω]
    (μ : CutMeasure Ω) (f : ℕ → Ω → CutReal) (hf : ∀ i ω, 0 ≤ f i ω)
    {center : CutReal} (hc : 0 ≤ center) (tolerance : ℕ → ConstructiveRational)
    (htolerance : ∀ ε : ConstructiveRational, 0 < ε → ∃ j, tolerance j ≤ ε)
    (hmeas : ∀ j k, MeasurableSet (squareDeviation f center (tolerance j) k))
    (decideEvent : ∀ s : Set Ω, MeasurableSet s → ∀ ω : Ω, Decidable (ω ∈ s))
    (htails : ∀ j (ε : ConstructiveRational), 0 < ε → ∃ N : ℕ, ∀ n : ℕ,
      partialSum (fun k => μ.value (squareDeviation f center (tolerance j) (N + k))
        (hmeas j (N + k))) n ≤ ofBase ε) :
    ∃ (bad : Set Ω) (hbad : MeasurableSet bad), μ.value bad hbad = 0 ∧
      ∀ ω ∉ bad, CutConvergesTo (cutAverage (fun i => f i ω)) center := by
  let E j := infinitelyOftenEvent (squareDeviation f center (tolerance j))
  have hE (j : ℕ) : MeasurableSet (E j) :=
    measurableSet_infinitelyOftenEvent (hmeas j) decideEvent
  have hzero (j : ℕ) : μ.value (E j) (hE j) = 0 :=
    first_borelCantelli μ _ (hmeas j) decideEvent (htails j)
  let bad := ⋃ j, E j
  refine ⟨bad, MeasurableSpace.measurableSet_iUnion _ _ hE,
    μ.value_iUnion_eq_zero E hE (fun j => decideEvent (E j) (hE j)) hzero, ?_⟩
  intro ω hω
  apply cutAverage_converges_of_square _ (fun i => hf i ω) hc
  intro ε hε
  obtain ⟨j, hj⟩ := htolerance ε hε
  have hnot : ω ∉ E j := fun h => hω (Set.mem_iUnion.mpr ⟨j, h⟩)
  obtain ⟨N, hN⟩ := eventually_not_mem_of_not_mem_infinitelyOftenEvent (hmeas j) decideEvent hnot
  refine ⟨N + 1, fun k hk => ?_⟩
  cases k with
  | zero => exact (Nat.not_succ_le_zero _ hk).elim
  | succ k =>
    have h := square_window_of_not_mem (hN k (Nat.le_of_succ_le_succ hk))
    have hle := ofBase_le_iff.mpr hj
    exact ⟨h.1.trans (BracketedReal.add_le_add (BracketedReal.le_refl _) hle),
      h.2.trans (BracketedReal.add_le_add (BracketedReal.le_refl _) hle)⟩

/-- A reciprocal-square bound at every reciprocal tolerance suffices for
almost-sure convergence. Constants can depend on the tolerance. -/
theorem cutAverage_almostSure_converges_of_reciprocalSquare_bounds [MeasurableSpace Ω]
    (μ : CutMeasure Ω) (f : ℕ → Ω → CutReal) (hf : ∀ i ω, 0 ≤ f i ω)
    {center : CutReal} (hc : 0 ≤ center)
    (hmeas : ∀ j k, MeasurableSet (squareDeviation f center (natReciprocal j) k))
    (decideEvent : ∀ s : Set Ω, MeasurableSet s → ∀ ω : Ω, Decidable (ω ∈ s))
    (hbound : ∀ j, ∃ C : ConstructiveRational, 0 ≤ C ∧ ∀ k,
      μ.value (squareDeviation f center (natReciprocal j) k) (hmeas j k) ≤
        ofBase (C * natReciprocal k ^ 2)) :
    ∃ (bad : Set Ω) (hbad : MeasurableSet bad), μ.value bad hbad = 0 ∧
      ∀ ω ∉ bad, CutConvergesTo (cutAverage (fun i => f i ω)) center := by
  have htol (ε : ConstructiveRational) (hε : 0 < ε) : ∃ j, natReciprocal j ≤ ε := by
    obtain ⟨j, hj⟩ := exists_mul_natReciprocal_lt 1 hε
    exact ⟨j, by simpa only [one_mul] using (hj j (Nat.le_refl _)).le⟩
  apply cutAverage_almostSure_converges_of_square_tails μ f hf hc natReciprocal htol hmeas decideEvent
  intro j ε hε
  obtain ⟨C, hC, hrate⟩ := hbound j
  exact exists_small_cut_partialSum_of_reciprocalSquare_bound C hC
    (fun k => μ.value _ (hmeas j k)) hrate ε hε

end PhiMeans.ChoiceFree
