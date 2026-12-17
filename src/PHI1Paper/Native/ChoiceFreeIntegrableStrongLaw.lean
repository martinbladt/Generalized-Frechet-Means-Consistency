module

public import PHI1Paper.Native.ChoiceFreeAlmostSureTruncation
public import PHI1Paper.Native.ChoiceFreeIntegrableChebyshev
public import PHI1Paper.Native.ChoiceFreeIntegrableSampleMoments
public import PHI1Paper.Native.ChoiceFreeIndependentIntegrableProducts
@[expose] public section

/-! # The cut-valued strong law with integrable marginals -/

open Set

namespace PhiMeans.ChoiceFree

open BracketedReal

variable {X Ω : Type*} [MeasurableSpace X] [MeasurableSpace Ω]

private local instance : IsOrderedRing CutReal := FiniteMeasurablePartition.cutOrderedRing

/-- The diagonal truncated observation minus its own deterministic mean. -/
def truncatedCutCenteredSamples {μ : CutMeasure X} {f : X → CutReal}
    (A : SimpleL1Representation μ f) (T : ℕ → Ω → X)
    (hE : ∀ k, MeasurableSet (integerTruncationEvent f k))
    (dE : ∀ k x, Decidable (x ∈ integerTruncationEvent f k)) : ℕ → Ω → CutReal :=
  fun k ω => truncatedCutSamples f T dE k ω - (A.integerTruncate k hE dE).integral

private theorem partialSum_sub (g h : ℕ → CutReal) (n : ℕ) :
    partialSum (fun i => g i - h i) n = partialSum g n - partialSum h n := by
  induction n with
  | zero => simp only [partialSum, sub_self]
  | succ n ih =>
    simp only [partialSum, ih]
    abel

/-- Centering each observation subtracts the average of the centers. -/
theorem cutAverage_sub (g h : ℕ → CutReal) (n : ℕ) :
    cutAverage (fun i => g i - h i) n = cutAverage g n - cutAverage h n := by
  simp only [cutAverage, partialSum_sub, sub_mul]

private def pullbackUnder {μ : CutMeasure X} {ν : CutMeasure Ω} {T : Ω → X}
    (hT : Measurable T) (hMap : ν.map T hT = μ) {f : X → CutReal}
    (A : SimpleL1Representation μ f) : SimpleL1Representation ν (f ∘ T) :=
  SimpleL1Representation.pullback (hMap.symm ▸ A)

private theorem integral_pullbackUnder {μ : CutMeasure X} {ν : CutMeasure Ω} {T : Ω → X}
    (hT : Measurable T) (hMap : ν.map T hT = μ) {f : X → CutReal}
    (A : SimpleL1Representation μ f) : (pullbackUnder hT hMap A).integral = A.integral := by
  subst μ
  exact SimpleL1Representation.integral_pullback A

private def truncatedCenteredSquareRep {μ : CutMeasure X} {ν : CutMeasure Ω} {f : X → CutReal}
    (A : SimpleL1Representation μ f) (T : ℕ → Ω → X) (hT : ∀ k, Measurable (T k))
    (hMap : ∀ k, ν.map (T k) (hT k) = μ)
    (hE : ∀ k, MeasurableSet (integerTruncationEvent f k))
    (dE : ∀ k x, Decidable (x ∈ integerTruncationEvent f k)) (i : ℕ) :
    SimpleL1Representation ν (fun ω => truncatedCutCenteredSamples A T hE dE i ω ^ 2) :=
  pullbackUnder (hT i) (hMap i) ((A.integerTruncate i hE dE).centeredSquare
    (A.integerTruncateSquare i hE dE))

/-- The reciprocal of the positive dyadic sample size. -/
theorem reciprocal_dyadicSampleCount (j k : ℕ) :
    fieldInverse (dyadicSampleCount j k : ConstructiveRational) =
      natReciprocal (dyadicSampleCount j k - 1) := by
  have h : 0 < dyadicSampleCount j k := Nat.mul_pos (Nat.succ_pos j) (Nat.pow_pos (by decide))
  rw [natReciprocal, Nat.sub_add_cancel (Nat.one_le_of_lt h)]

/-- The canonical exceptional set under vanishing centered cross moments. -/
theorem cutAverage_almostSure_converges_of_integrable_centeredCross_zero_on_compl
    {μ : CutMeasure X} (ν : CutMeasure Ω) {f : X → CutReal} (A : SimpleL1Representation μ f)
    (hprob : μ.total = 1) (hf : ∀ x, 0 ≤ f x)
    (T : ℕ → Ω → X) (hT : ∀ k, Measurable (T k))
    (hMap : ∀ k, ν.map (T k) (hT k) = μ)
    (hE : ∀ k, MeasurableSet (integerTruncationEvent f k))
    (dE : ∀ k x, Decidable (x ∈ integerTruncationEvent f k))
    (cross : ∀ i j, i ≠ j → SimpleL1Representation ν (fun ω =>
      truncatedCutCenteredSamples A T hE dE i ω * truncatedCutCenteredSamples A T hE dE j ω))
    (hcross : ∀ i j hne, (cross i j hne).integral = 0)
    (decideEvent : ∀ s : Set Ω, MeasurableSet s → ∀ ω, Decidable (ω ∈ s))
    (hmeas : ∀ s j k, MeasurableSet (dyadicAverageDeviation
      (truncatedCutSamples f T dE) (truncatedCutExpectedAverage A hE dE) (natReciprocal s) j k)) :
    ν.value (cutStrongLawBadSet A T hE dE) (measurableSet_cutStrongLawBadSet A T hT hE dE decideEvent hmeas) = 0 ∧
      ∀ ω ∉ cutStrongLawBadSet A T hE dE, CutConvergesTo (cutAverage (fun i => f (T i ω))) A.integral := by
  let g := truncatedCutCenteredSamples A T hE dE
  let P (i j : ℕ) : SimpleL1Representation ν (fun ω => g i ω * g j ω) :=
    if h : i = j then by
      subst j
      simpa only [pow_two] using truncatedCenteredSquareRep A T hT hMap hE dE i
    else cross i j h
  have hP (i j : ℕ) (h : j < i) : (P i j).integral = 0 := by
    have hn : i ≠ j := (Nat.ne_of_lt h).symm
    simpa only [P, dif_neg hn] using hcross i j hn
  let v (i : ℕ) := ((A.integerTruncate i hE dE).centeredSquare
    (A.integerTruncateSquare i hE dE)).integral
  have hv (i : ℕ) : 0 ≤ v i := by
    apply SimpleL1Representation.integral_nonneg
    intro x
    rw [← FiniteMeasurablePartition.cutAbs_sq]
    exact pow_nonneg (cutAbs_nonneg _) _
  have hDiag (i : ℕ) : (P i i).integral = v i := by
    calc
      _ = (truncatedCenteredSquareRep A T hT hMap hE dE i).integral :=
        SimpleL1Representation.integral_congr_target _ _ (fun ω => (pow_two (g i ω)).symm)
      _ = _ := integral_pullbackUnder (hT i) (hMap i) _
  let S (j k : ℕ) : SimpleL1Representation ν (fun ω =>
      (cutAverage (fun i => truncatedCutSamples f T dE i ω) (dyadicSampleCount j k) -
        truncatedCutExpectedAverage A hE dE (dyadicSampleCount j k)) ^ 2) := by
    have he (ω : Ω) : cutAverage (fun i => g i ω) (dyadicSampleCount j k) =
        cutAverage (fun i => truncatedCutSamples f T dE i ω) (dyadicSampleCount j k) -
          truncatedCutExpectedAverage A hE dE (dyadicSampleCount j k) := cutAverage_sub _ _ _
    exact (funext fun ω => congrArg (· ^ (2 : ℕ)) (he ω)) ▸
      SimpleL1Representation.finiteAverageSquare P (dyadicSampleCount j k)
  have hS (j k : ℕ) : (S j k).integral ≤ dyadicPrefixVariance v j k := by
    have hpow (d : ConstructiveRational) : (ofBase d : CutReal) ^ 2 = ofBase (d ^ 2) := by
      simp only [pow_two, ofBase_mul]
    have he : (S j k).integral =
        (SimpleL1Representation.finiteAverageSquare P (dyadicSampleCount j k)).integral :=
      SimpleL1Representation.integral_congr_target _ _ (fun ω =>
        congrArg (· ^ (2 : ℕ)) (cutAverage_sub
          (fun i => truncatedCutSamples f T dE i ω)
          (fun i => (A.integerTruncate i hE dE).integral) (dyadicSampleCount j k)).symm)
    rw [he, SimpleL1Representation.integral_finiteAverageSquare_of_cross_zero P hP,
      reciprocal_dyadicSampleCount, hpow, show (fun i => (P i i).integral) = v from funext hDiag]
    exact BracketedReal.le_refl _
  apply cutAverage_almostSure_converges_of_truncated_dyadic_tails_on_compl ν A hf T hT hMap hE dE
    decideEvent hmeas
  exact dyadicDeviation_tails_of_secondMoments ν _ _ hmeas decideEvent hv
    (A.integerTruncate_weighted_variance_small hprob hE dE) S hS

/-- Strong law for a represented nonnegative integrable marginal and
identically distributed samples. The pairwise centered products of the
diagonal truncations are required to be represented with integral zero.
This second-moment hypothesis is the only use of independence in the proof. -/
theorem cutAverage_almostSure_converges_of_integrable_centeredCross_zero
    {μ : CutMeasure X} (ν : CutMeasure Ω) {f : X → CutReal} (A : SimpleL1Representation μ f)
    (hprob : μ.total = 1) (hf : ∀ x, 0 ≤ f x)
    (T : ℕ → Ω → X) (hT : ∀ k, Measurable (T k))
    (hMap : ∀ k, ν.map (T k) (hT k) = μ)
    (hE : ∀ k, MeasurableSet (integerTruncationEvent f k))
    (dE : ∀ k x, Decidable (x ∈ integerTruncationEvent f k))
    (cross : ∀ i j, i ≠ j → SimpleL1Representation ν (fun ω =>
      truncatedCutCenteredSamples A T hE dE i ω * truncatedCutCenteredSamples A T hE dE j ω))
    (hcross : ∀ i j hne, (cross i j hne).integral = 0)
    (decideEvent : ∀ s : Set Ω, MeasurableSet s → ∀ ω, Decidable (ω ∈ s))
    (hmeas : ∀ s j k, MeasurableSet (dyadicAverageDeviation
      (truncatedCutSamples f T dE) (truncatedCutExpectedAverage A hE dE) (natReciprocal s) j k)) :
    ∃ (bad : Set Ω) (hbad : MeasurableSet bad), ν.value bad hbad = 0 ∧
      ∀ ω ∉ bad, CutConvergesTo (cutAverage (fun i => f (T i ω))) A.integral :=
  ⟨cutStrongLawBadSet A T hE dE, measurableSet_cutStrongLawBadSet A T hT hE dE decideEvent hmeas,
    cutAverage_almostSure_converges_of_integrable_centeredCross_zero_on_compl
      ν A hprob hf T hT hMap hE dE cross hcross decideEvent hmeas⟩

/-- Strong law for pairwise independent samples on the complement of the canonical exceptional set. -/
theorem cutAverage_almostSure_converges_of_pairwiseIndependent_integrable_on_compl
    {μ : CutMeasure X} (ν : CutMeasure Ω) {f : X → CutReal} (A : SimpleL1Representation μ f)
    (hprob : μ.total = 1) (hf : ∀ x, 0 ≤ f x)
    (T : ℕ → Ω → X) (hT : ∀ k, Measurable (T k))
    (hMap : ∀ k, ν.map (T k) (hT k) = μ)
    (hind : ∀ i j, i ≠ j → CutEventIndependent ν (hT i) (hT j))
    (hE : ∀ k, MeasurableSet (integerTruncationEvent f k))
    (dE : ∀ k x, Decidable (x ∈ integerTruncationEvent f k))
    (decideEvent : ∀ s : Set Ω, MeasurableSet s → ∀ ω, Decidable (ω ∈ s))
    (hmeas : ∀ s j k, MeasurableSet (dyadicAverageDeviation
      (truncatedCutSamples f T dE) (truncatedCutExpectedAverage A hE dE) (natReciprocal s) j k)) :
    ν.value (cutStrongLawBadSet A T hE dE) (measurableSet_cutStrongLawBadSet A T hT hE dE decideEvent hmeas) = 0 ∧
      ∀ ω ∉ cutStrongLawBadSet A T hE dE, CutConvergesTo (cutAverage (fun i => f (T i ω))) A.integral := by
  let cross (i j : ℕ) (_ : i ≠ j) : SimpleL1Representation ν (fun ω =>
      truncatedCutCenteredSamples A T hE dE i ω * truncatedCutCenteredSamples A T hE dE j ω) :=
    (A.integerTruncate i hE dE).centeredMulOfMaps (A.integerTruncate j hE dE)
      (hMap i) (hMap j) (SimpleL1Representation.natCastCut_nonneg (i + 1))
      (SimpleL1Representation.natCastCut_nonneg (j + 1))
      (cutAbs_integerTruncation_le f i dE) (cutAbs_integerTruncation_le f j dE)
  have hcross (i j : ℕ) (hne : i ≠ j) : (cross i j hne).integral = 0 :=
    (A.integerTruncate i hE dE).integral_centeredMulOfMaps_eq_zero (A.integerTruncate j hE dE)
      (hMap i) (hMap j) hprob hprob (hind i j hne)
      (SimpleL1Representation.natCastCut_nonneg (i + 1))
      (SimpleL1Representation.natCastCut_nonneg (j + 1))
      (cutAbs_integerTruncation_le f i dE) (cutAbs_integerTruncation_le f j dE)
  exact cutAverage_almostSure_converges_of_integrable_centeredCross_zero_on_compl
    ν A hprob hf T hT hMap hE dE cross hcross decideEvent hmeas

/-- Strong law for a represented nonnegative integrable marginal and
pairwise independent identically distributed sample maps. Independence is
the factorization of probabilities of pairs of measurable pullback events. -/
theorem cutAverage_almostSure_converges_of_pairwiseIndependent_integrable
    {μ : CutMeasure X} (ν : CutMeasure Ω) {f : X → CutReal} (A : SimpleL1Representation μ f)
    (hprob : μ.total = 1) (hf : ∀ x, 0 ≤ f x)
    (T : ℕ → Ω → X) (hT : ∀ k, Measurable (T k))
    (hMap : ∀ k, ν.map (T k) (hT k) = μ)
    (hind : ∀ i j, i ≠ j → CutEventIndependent ν (hT i) (hT j))
    (hE : ∀ k, MeasurableSet (integerTruncationEvent f k))
    (dE : ∀ k x, Decidable (x ∈ integerTruncationEvent f k))
    (decideEvent : ∀ s : Set Ω, MeasurableSet s → ∀ ω, Decidable (ω ∈ s))
    (hmeas : ∀ s j k, MeasurableSet (dyadicAverageDeviation
      (truncatedCutSamples f T dE) (truncatedCutExpectedAverage A hE dE) (natReciprocal s) j k)) :
    ∃ (bad : Set Ω) (hbad : MeasurableSet bad), ν.value bad hbad = 0 ∧
      ∀ ω ∉ bad, CutConvergesTo (cutAverage (fun i => f (T i ω))) A.integral :=
  ⟨cutStrongLawBadSet A T hE dE, measurableSet_cutStrongLawBadSet A T hT hE dE decideEvent hmeas,
    cutAverage_almostSure_converges_of_pairwiseIndependent_integrable_on_compl
      ν A hprob hf T hT hMap hind hE dE decideEvent hmeas⟩

end PhiMeans.ChoiceFree
