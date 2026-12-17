module

public import PHI1Paper.Native.ChoiceFreeTruncatedIntegral
public import PHI1Paper.Native.ChoiceFreeDyadicVariance
public import PHI1Paper.Native.ChoiceFreeAlmostSureDyadicAverages
@[expose] public section

/-! # Chebyshev bounds from explicit represented second moments -/

namespace PhiMeans.ChoiceFree

open Set BracketedReal

private local instance (priority := 2000) : IsOrderedRing ConstructiveRational :=
  BracketedReal.orderedRingOfStrictLinearOrder

private local instance : IsOrderedRing CutReal := FiniteMeasurablePartition.cutOrderedRing

private theorem cutAbs_eq_self {x : CutReal} (hx : 0 ≤ x) : cutAbs x = x := by
  have hn : -x ≤ 0 := by
    have h := BracketedReal.add_le_add (BracketedReal.le_refl (-x)) hx
    rwa [_root_.add_zero, neg_add_cancel] at h
  rw [cutAbs, posPart_of_nonneg hx, posPart_of_nonpos hn, _root_.add_zero]

namespace SimpleL1Representation

variable {Ω : Type*} [MeasurableSpace Ω] {μ : CutMeasure Ω} {g : Ω → CutReal}

/-- Chebyshev's bound for an explicit representation of the squared deviation. The event may
be any decidable measurable subset of the deviation event. -/
theorem chebyshev (S : SimpleL1Representation μ (fun ω => g ω ^ 2))
    {E : Set Ω} (hE : MeasurableSet E) (dE : ∀ ω, Decidable (ω ∈ E))
    {ε : ConstructiveRational} (hε : 0 < ε) (hTail : ∀ ω ∈ E, ofBase ε ≤ cutAbs (g ω)) :
    μ.value E hE ≤ ofBase (fieldInverse ε ^ 2) * S.integral := by
  have hn (ω : Ω) : 0 ≤ g ω ^ 2 := by
    rw [← FiniteMeasurablePartition.cutAbs_sq]
    exact pow_nonneg (cutAbs_nonneg _) _
  have he : S.absolute.integral = S.integral :=
    S.absolute.integral_congr_target S (fun ω => cutAbs_eq_self (hn ω))
  have hε₀ : (0 : CutReal) ≤ ofBase ε := ofBase_le_iff.mpr hε.le
  have hp : (0 : CutReal) ≤ ofBase (ε ^ 2) := ofBase_le_iff.mpr (pow_nonneg hε.le _)
  have h := S.markov hE dE hp (fun ω hω => by
    calc
      _ = ofBase ε * ofBase ε := by rw [pow_two, ofBase_mul]
      _ ≤ cutAbs (g ω) * cutAbs (g ω) := mul_le_mul_of_nonnegative hε₀ hε₀ (hTail ω hω) (hTail ω hω)
      _ = g ω ^ 2 := by rw [← pow_two, FiniteMeasurablePartition.cutAbs_sq]
      _ ≤ _ := le_cutAbs _)
  rw [he] at h
  have hq : fieldInverse ε * ε = 1 := by
    simpa only [fieldRatio, one_mul] using fieldRatio_mul_cancel (1 : ConstructiveRational) ε hε.ne'
  have hI : (ofBase (fieldInverse ε ^ 2) : CutReal) * ofBase (ε ^ 2) = 1 := by
    rw [← ofBase_mul, ← mul_pow, hq, one_pow]
    rfl
  have hc : (0 : CutReal) ≤ ofBase (fieldInverse ε ^ 2) := ofBase_le_iff.mpr (sq_nonneg _)
  have hb := mul_le_mul_of_nonneg_left h hc
  rwa [← mul_assoc, hI, one_mul] at hb

end SimpleL1Representation

/-- A represented mean-squared deviation bound at each dyadic sample size supplies the Cauchy
tail bound for the measured deviation events. -/
theorem dyadicDeviation_tails_of_secondMoments {Ω : Type*} [MeasurableSpace Ω]
    (μ : CutMeasure Ω) (f : ℕ → Ω → CutReal) (target : ℕ → CutReal)
    (hmeas : ∀ s j k, MeasurableSet (dyadicAverageDeviation f target (natReciprocal s) j k))
    (decideEvent : ∀ s : Set Ω, MeasurableSet s → ∀ ω, Decidable (ω ∈ s))
    {v : ℕ → CutReal} (hv : ∀ i, 0 ≤ v i)
    (hTail : ∀ ε : ConstructiveRational, 0 < ε → ∃ N : ℕ, ∀ n : ℕ,
      partialSum (fun k => ofBase (natReciprocal (N + k) ^ 2) * v (N + k)) n ≤ ofBase ε)
    (S : ∀ j k, SimpleL1Representation μ (fun ω =>
      (cutAverage (fun i => f i ω) (dyadicSampleCount j k) - target (dyadicSampleCount j k)) ^ 2))
    (hS : ∀ j k, (S j k).integral ≤ dyadicPrefixVariance v j k) :
    ∀ s j (ε : ConstructiveRational), 0 < ε → ∃ N : ℕ, ∀ n : ℕ,
      partialSum (fun k => μ.value (dyadicAverageDeviation f target (natReciprocal s) j (N + k))
        (hmeas s j (N + k))) n ≤ ofBase ε := by
  intro s j
  let C : CutReal := ofBase (fieldInverse (natReciprocal s) ^ 2)
  have hC : 0 ≤ C := ofBase_le_iff.mpr (sq_nonneg _)
  apply dyadicPrefixVariance_eventTails_small μ hv hTail j hC _ (hmeas s j)
  intro k
  have h := (S j k).chebyshev (hmeas s j k) (decideEvent _ (hmeas s j k))
    (natReciprocal_pos s) (fun _ h => h)
  exact h.trans (mul_le_mul_of_nonneg_left (hS j k) hC)

/-- A represented mean-squared deviation bound at each dyadic sample size supplies the measured
deviation tails used in almost-sure interpolation. -/
theorem cutAverage_almostSure_converges_of_dyadic_secondMoments {Ω : Type*} [MeasurableSpace Ω]
    (μ : CutMeasure Ω) (f : ℕ → Ω → CutReal) (hf : ∀ i ω, 0 ≤ f i ω)
    (target : ℕ → CutReal) {center : CutReal} (hc : 0 ≤ center)
    (htarget : CutConvergesTo target center)
    (hmeas : ∀ s j k, MeasurableSet (dyadicAverageDeviation f target (natReciprocal s) j k))
    (decideEvent : ∀ s : Set Ω, MeasurableSet s → ∀ ω, Decidable (ω ∈ s))
    {v : ℕ → CutReal} (hv : ∀ i, 0 ≤ v i)
    (hTail : ∀ ε : ConstructiveRational, 0 < ε → ∃ N : ℕ, ∀ n : ℕ,
      partialSum (fun k => ofBase (natReciprocal (N + k) ^ 2) * v (N + k)) n ≤ ofBase ε)
    (S : ∀ j k, SimpleL1Representation μ (fun ω =>
      (cutAverage (fun i => f i ω) (dyadicSampleCount j k) - target (dyadicSampleCount j k)) ^ 2))
    (hS : ∀ j k, (S j k).integral ≤ dyadicPrefixVariance v j k) :
    ∃ (bad : Set Ω) (hbad : MeasurableSet bad), μ.value bad hbad = 0 ∧
      ∀ ω ∉ bad, CutConvergesTo (cutAverage (fun i => f i ω)) center :=
  cutAverage_almostSure_converges_of_dyadic_tails μ f hf target hc htarget hmeas decideEvent
    (dyadicDeviation_tails_of_secondMoments μ f target hmeas decideEvent hv hTail S hS)

end PhiMeans.ChoiceFree
