module

public import PHI1Paper.Native.ChoiceFreeCutFiniteIntegralSecondMoment
public import PHI1Paper.Native.ChoiceFreeCutMeasurableIntegrableSLLN
@[expose] public section

/-! # Strong law from the actual finite lower integral

Only bounded integer truncations are represented in the legacy L1 calculus.
The unbounded observable enters through its finite lower-simple integral.
The exceptional event is the canonical union of the dyadic-deviation and
integer-exceedance limsup events. Propositional EM is explicit throughout.
-/

namespace PhiMeans.ChoiceFree.ExtendedCutIntegral

open Set BracketedReal MeasureUniqueness
set_option autoImplicit false
local notation "C" => CutReal
local notation "Q" => ConstructiveRational
local notation "q" => (ofBase : Q → C)

private local instance (priority := 2000) : IsOrderedRing Q :=
  BracketedReal.orderedRingOfStrictLinearOrder
private local instance (priority := 2000) : NoMaxOrder Q :=
  ⟨fun a => ⟨a + 1, lt_add_of_pos_right a ConstructiveRational.zero_lt_fraction_one⟩⟩
private local instance : IsOrderedRing C := FiniteMeasurablePartition.cutOrderedRing

variable {X Ω : Type*} [MeasurableSpace X] [MeasurableSpace Ω]

/-- Average of the means of a supplied, explicitly defined family of bounded
integer truncations. No representation of the original observable is used. -/
def finiteTruncatedExpectedAverage {μ : CutMeasure X} {f : X → C}
    {hE : ∀ k, MeasurableSet (integerTruncationEvent f k)}
    {em : ∀ P : Prop, P ∨ ¬ P}
    (B : ∀ k, SimpleL1Representation μ (relationalIntegerTruncation f k hE em)) : ℕ → C :=
  cutAverage (fun k => (B k).integral)

/-- The diagonal bounded observations, centered at their own means. -/
def finiteTruncatedCenteredSamples {μ : CutMeasure X} {f : X → C}
    {hE : ∀ k, MeasurableSet (integerTruncationEvent f k)}
    {em : ∀ P : Prop, P ∨ ¬ P}
    (B : ∀ k, SimpleL1Representation μ (relationalIntegerTruncation f k hE em))
    (T : ℕ → Ω → X) : ℕ → Ω → C :=
  fun k ω => relationalTruncatedCutSamples f T hE em k ω - (B k).integral

/-- One canonical bad event, with no chosen family of null covers. -/
def finiteTruncatedBadSet {μ : CutMeasure X} {f : X → C}
    {hE : ∀ k, MeasurableSet (integerTruncationEvent f k)}
    {em : ∀ P : Prop, P ∨ ¬ P}
    (B : ∀ k, SimpleL1Representation μ (relationalIntegerTruncation f k hE em))
    (T : ℕ → Ω → X) : Set Ω :=
  cutDyadicBadSet (relationalTruncatedCutSamples f T hE em)
    (finiteTruncatedExpectedAverage B) ∪
      infinitelyOftenEvent (fun k => (T k) ⁻¹' integerTruncationEvent f k)

theorem measurableSet_finiteTruncatedBadSet {μ : CutMeasure X} {f : X → C}
    {hE : ∀ k, MeasurableSet (integerTruncationEvent f k)}
    {em : ∀ P : Prop, P ∨ ¬ P}
    (B : ∀ k, SimpleL1Representation μ (relationalIntegerTruncation f k hE em))
    (T : ℕ → Ω → X) (hT : ∀ k, Measurable (T k))
    (hmeas : ∀ s j k, MeasurableSet (dyadicAverageDeviation
      (relationalTruncatedCutSamples f T hE em) (finiteTruncatedExpectedAverage B)
      (natReciprocal s) j k)) :
    MeasurableSet (finiteTruncatedBadSet B T) :=
  measurableSet_union (measurableSet_cutDyadicBadSetOfEM _ _ hmeas em)
    (measurable_infinitelyOften_of_em em _ (fun k => hT k (hE k)))

/-- The auxiliary deviation events inherit measurability from the observable.
Their deterministic centers are the actual bounded-truncation means. -/
theorem measurable_finiteTruncatedDyadic {μ : CutMeasure X} {f : X → C}
    {hE : ∀ k, MeasurableSet (integerTruncationEvent f k)}
    {em : ∀ P : Prop, P ∨ ¬ P}
    (B : ∀ k, SimpleL1Representation μ (relationalIntegerTruncation f k hE em))
    (hfm : HasMeasurableCutLowerRays f)
    (T : ℕ → Ω → X) (hT : ∀ k, Measurable (T k)) :
    ∀ s j k, MeasurableSet (dyadicAverageDeviation
      (relationalTruncatedCutSamples f T hE em) (finiteTruncatedExpectedAverage B)
      (natReciprocal s) j k) := by
  intro s j k
  apply measurable_dyadicAverageDeviation_of_lowerRays em
  intro i
  exact HasMeasurableCutLowerRays.comp
    (HasMeasurableCutLowerRays.integerTruncate em hfm hE i) (hT i)

/-- Deterministic/probabilistic assembly from the three truncation estimates.
The final finite-integral theorem below supplies these estimates internally. -/
theorem cutAverage_almostSure_converges_of_finiteTruncated_dyadic_tails
    {μ : CutMeasure X} (ν : CutMeasure Ω) {f : X → C}
    (hf : ∀ x, 0 ≤ f x)
    (hE : ∀ k, MeasurableSet (integerTruncationEvent f k))
    (em : ∀ P : Prop, P ∨ ¬ P)
    (B : ∀ k, SimpleL1Representation μ (relationalIntegerTruncation f k hE em))
    {m : C} (hm : 0 ≤ m) (hMean : CutConvergesTo (fun k => (B k).integral) m)
    (hTail : ∀ ε : Q, 0 < ε → ∃ N : ℕ, ∀ n : ℕ,
      partialSum (fun k => μ.value (integerTruncationEvent f (N+k)) (hE (N+k))) n ≤ q ε)
    (T : ℕ → Ω → X) (hT : ∀ k, Measurable (T k))
    (hMap : ∀ k, ν.map (T k) (hT k) = μ)
    (hmeas : ∀ s j k, MeasurableSet (dyadicAverageDeviation
      (relationalTruncatedCutSamples f T hE em) (finiteTruncatedExpectedAverage B)
      (natReciprocal s) j k))
    (htails : ∀ s j (ε : Q), 0 < ε → ∃ N : ℕ, ∀ n : ℕ,
      partialSum (fun k => ν.value (dyadicAverageDeviation
        (relationalTruncatedCutSamples f T hE em) (finiteTruncatedExpectedAverage B)
        (natReciprocal s) j (N+k)) (hmeas s j (N+k))) n ≤ q ε) :
    ν.value (finiteTruncatedBadSet B T)
      (measurableSet_finiteTruncatedBadSet B T hT hmeas) = 0 ∧
      ∀ ω ∉ finiteTruncatedBadSet B T,
        CutConvergesTo (cutAverage (fun i => f (T i ω))) m := by
  have hnon (k : ℕ) (ω : Ω) : 0 ≤ relationalTruncatedCutSamples f T hE em k ω := by
    change 0 ≤ relationalIntegerTruncation f k hE em (T k ω)
    rcases em (T k ω ∈ integerTruncationEvent f k) with h | h
    · rw [relationalIntegerTruncation_of_mem f k hE em h]
    · rw [relationalIntegerTruncation_of_not_mem f k hE em h]
      exact hf _
  let badD := cutDyadicBadSet (relationalTruncatedCutSamples f T hE em)
    (finiteTruncatedExpectedAverage B)
  have hbadD : MeasurableSet badD := measurableSet_cutDyadicBadSetOfEM _ _ hmeas em
  obtain ⟨hzeroD,hconv⟩ := cutAverage_almostSure_converges_of_dyadic_tailsOfEM_on_compl
    ν (relationalTruncatedCutSamples f T hE em) hnon (finiteTruncatedExpectedAverage B)
    hm (CutConvergesTo.cutAverage hMean) hmeas em htails
  let E k := (T k) ⁻¹' integerTruncationEvent f k
  have hpre (k : ℕ) : MeasurableSet (E k) := hT k (hE k)
  have hSampleTail : ∀ ε : Q, 0 < ε → ∃ N : ℕ, ∀ n : ℕ,
      partialSum (fun k => ν.value (E (N+k)) (hpre (N+k))) n ≤ q ε := by
    intro ε hε
    obtain ⟨N,hN⟩ := hTail ε hε
    refine ⟨N,fun n => ?_⟩
    have he (k : ℕ) : ν.value (E k) (hpre k) =
        μ.value (integerTruncationEvent f k) (hE k) :=
      congrArg (fun M : CutMeasure X => M.value (integerTruncationEvent f k) (hE k)) (hMap k)
    rw [show (fun k => ν.value (E (N+k)) (hpre (N+k))) =
      (fun k => μ.value (integerTruncationEvent f (N+k)) (hE (N+k))) from funext (fun k => he (N+k))]
    exact hN n
  let badT := infinitelyOftenEvent E
  have hbadT : MeasurableSet badT := measurable_infinitelyOften_of_em em E hpre
  have hzeroT : ν.value badT hbadT = 0 := first_borelCantelli_of_em em ν E hpre hSampleTail
  refine ⟨value_union_zero_of_em em ν hbadD hbadT hzeroD hzeroT,?_⟩
  intro ω hω
  have hωD : ω ∉ badD := fun h => hω (Or.inl h)
  have hωT : ω ∉ badT := fun h => hω (Or.inr h)
  apply cutAverage_converges_of_eventually_eq _ (hconv ω hωD)
  obtain ⟨N,hN⟩ := eventually_not_mem_infinitelyOften_of_em em E hωT
  exact ⟨N,fun k hk => (relationalIntegerTruncation_of_not_mem f k hE em (hN k hk)).symm⟩

private def boundedPullbackUnder {μ : CutMeasure X} {ν : CutMeasure Ω} {T : Ω → X}
    (hT : Measurable T) (hMap : ν.map T hT = μ) {f : X → C}
    (A : SimpleL1Representation μ f) : SimpleL1Representation ν (f ∘ T) :=
  SimpleL1Representation.pullback (hMap.symm ▸ A)

private theorem integral_boundedPullbackUnder {μ : CutMeasure X} {ν : CutMeasure Ω}
    {T : Ω → X} (hT : Measurable T) (hMap : ν.map T hT = μ) {f : X → C}
    (A : SimpleL1Representation μ f) : (boundedPullbackUnder hT hMap A).integral = A.integral := by
  subst μ
  exact SimpleL1Representation.integral_pullback A

/-- Pairwise independence supplies all centered cross moments for the bounded
truncations. Their variance tails and mean convergence are the only unbounded
analysis inputs in this assembly theorem. -/
theorem cutAverage_almostSure_converges_of_boundedTruncations_on_compl
    {μ : CutMeasure X} (ν : CutMeasure Ω) {f : X → C}
    (hprob : μ.total = 1) (hf : ∀ x, 0 ≤ f x)
    (hfm : HasMeasurableCutLowerRays f)
    (hE : ∀ k, MeasurableSet (integerTruncationEvent f k))
    (em : ∀ P : Prop, P ∨ ¬ P)
    (B : ∀ k, SimpleL1Representation μ (relationalIntegerTruncation f k hE em))
    (Sq : ∀ k, SimpleL1Representation μ (fun x => relationalIntegerTruncation f k hE em x ^ 2))
    {m : C} (hm : 0 ≤ m) (hMean : CutConvergesTo (fun k => (B k).integral) m)
    (hTail : ∀ ε : Q, 0 < ε → ∃ N : ℕ, ∀ n : ℕ,
      partialSum (fun k => μ.value (integerTruncationEvent f (N+k)) (hE (N+k))) n ≤ q ε)
    (hVariance : ∀ ε : Q, 0 < ε → ∃ N : ℕ, ∀ n : ℕ,
      partialSum (fun k => q (natReciprocal (N+k)^2) *
        ((B (N+k)).centeredSquare (Sq (N+k))).integral) n ≤ q ε)
    (T : ℕ → Ω → X) (hT : ∀ k, Measurable (T k))
    (hMap : ∀ k, ν.map (T k) (hT k) = μ)
    (hind : ∀ i j, i ≠ j → CutEventIndependent ν (hT i) (hT j)) :
    ν.value (finiteTruncatedBadSet B T)
      (measurableSet_finiteTruncatedBadSet B T hT
        (measurable_finiteTruncatedDyadic B hfm T hT)) = 0 ∧
      ∀ ω ∉ finiteTruncatedBadSet B T,
        CutConvergesTo (cutAverage (fun i => f (T i ω))) m := by
  let g := finiteTruncatedCenteredSamples B T
  let diag (i : ℕ) : SimpleL1Representation ν (fun ω => g i ω ^ 2) :=
    boundedPullbackUnder (hT i) (hMap i) ((B i).centeredSquare (Sq i))
  let cross (i j : ℕ) (_ : i ≠ j) : SimpleL1Representation ν (fun ω => g i ω * g j ω) :=
    (B i).centeredMulOfMaps (B j) (hMap i) (hMap j)
      (SimpleL1Representation.natCastCut_nonneg (i+1))
      (SimpleL1Representation.natCastCut_nonneg (j+1))
      (cutAbs_relationalIntegerTruncation_le f i hE em)
      (cutAbs_relationalIntegerTruncation_le f j hE em)
  have hcross (i j : ℕ) (hne : i ≠ j) : (cross i j hne).integral = 0 :=
    (B i).integral_centeredMulOfMaps_eq_zero (B j) (hMap i) (hMap j) hprob hprob (hind i j hne)
      (SimpleL1Representation.natCastCut_nonneg (i+1))
      (SimpleL1Representation.natCastCut_nonneg (j+1))
      (cutAbs_relationalIntegerTruncation_le f i hE em)
      (cutAbs_relationalIntegerTruncation_le f j hE em)
  let P (i j : ℕ) : SimpleL1Representation ν (fun ω => g i ω * g j ω) :=
    if h : i = j then by
      subst j
      simpa only [pow_two] using diag i
    else cross i j h
  have hP (i j : ℕ) (h : j < i) : (P i j).integral = 0 := by
    have hn : i ≠ j := (Nat.ne_of_lt h).symm
    simpa only [P,dif_neg hn] using hcross i j hn
  let v (i : ℕ) := ((B i).centeredSquare (Sq i)).integral
  have hv (i : ℕ) : 0 ≤ v i := by
    apply SimpleL1Representation.integral_nonneg
    intro x
    rw [← FiniteMeasurablePartition.cutAbs_sq]
    exact pow_nonneg (cutAbs_nonneg _) _
  have hDiag (i : ℕ) : (P i i).integral = v i := by
    calc
      _ = (diag i).integral :=
        SimpleL1Representation.integral_congr_target _ _ (fun ω => (pow_two (g i ω)).symm)
      _ = _ := integral_boundedPullbackUnder (hT i) (hMap i) _
  let S (j k : ℕ) : SimpleL1Representation ν (fun ω =>
      (cutAverage (fun i => relationalTruncatedCutSamples f T hE em i ω) (dyadicSampleCount j k) -
        finiteTruncatedExpectedAverage B (dyadicSampleCount j k)) ^ 2) := by
    have he (ω : Ω) : cutAverage (fun i => g i ω) (dyadicSampleCount j k) =
        cutAverage (fun i => relationalTruncatedCutSamples f T hE em i ω) (dyadicSampleCount j k) -
          finiteTruncatedExpectedAverage B (dyadicSampleCount j k) := cutAverage_sub _ _ _
    exact (funext fun ω => congrArg (· ^ (2 : ℕ)) (he ω)) ▸
      SimpleL1Representation.finiteAverageSquare P (dyadicSampleCount j k)
  have hS (j k : ℕ) : (S j k).integral ≤ dyadicPrefixVariance v j k := by
    have hpow (d : Q) : (q d : C)^2 = q (d^2) := by
      simp only [pow_two,ofBase_mul]
    have he : (S j k).integral =
        (SimpleL1Representation.finiteAverageSquare P (dyadicSampleCount j k)).integral :=
      SimpleL1Representation.integral_congr_target _ _ (fun ω =>
        congrArg (· ^ (2 : ℕ)) (cutAverage_sub
          (fun i => relationalTruncatedCutSamples f T hE em i ω)
          (fun i => (B i).integral) (dyadicSampleCount j k)).symm)
    rw [he,SimpleL1Representation.integral_finiteAverageSquare_of_cross_zero P hP,
      reciprocal_dyadicSampleCount,hpow,show (fun i => (P i i).integral) = v from funext hDiag]
    exact BracketedReal.le_refl _
  have hmeas := measurable_finiteTruncatedDyadic B hfm T hT
  apply cutAverage_almostSure_converges_of_finiteTruncated_dyadic_tails
    ν hf hE em B hm hMean hTail T hT hMap hmeas
  exact dyadicDeviation_tails_of_secondMomentsOfEM ν _ _ hmeas em hv hVariance S hS

/-- Canonically defined exceptional event for the finite-value strong law.
This definition does not need a finite-integral proof or a null-set selector. -/
def finiteValueStrongLawBadSet (em : ∀ P : Prop, P ∨ ¬ P) (μ : CutMeasure X)
    {f : X → C} (hf : ∀ x, 0 ≤ f x) (hfm : HasMeasurableCutLowerRays f)
    (T : ℕ → Ω → X) : Set Ω :=
  let hE := HasMeasurableCutLowerRays.integerTail em hfm
  finiteTruncatedBadSet (fun n => finiteIntegerTruncationRepresentation em μ hf hfm hE n) T

theorem measurableSet_finiteValueStrongLawBadSet (em : ∀ P : Prop, P ∨ ¬ P)
    (μ : CutMeasure X) {f : X → C} (hf : ∀ x, 0 ≤ f x)
    (hfm : HasMeasurableCutLowerRays f) (T : ℕ → Ω → X) (hT : ∀ k, Measurable (T k)) :
    MeasurableSet (finiteValueStrongLawBadSet em μ hf hfm T) :=
  measurableSet_finiteTruncatedBadSet _ T hT (measurable_finiteTruncatedDyadic _ hfm T hT)

/-- Nonnegative scalar strong law on the complement of the canonical bad set.
All truncation representations, event measurability, mean convergence and
second-moment tails are derived internally. The sample law is supplied. -/
theorem cutAverage_almostSure_converges_of_pairwiseIndependent_finiteValue_on_compl
    {μ : CutMeasure X} (ν : CutMeasure Ω) {f : X → C}
    (hf : ∀ x, 0 ≤ f x) (hfm : HasMeasurableCutLowerRays f)
    (hFin : HasFiniteValue μ f) (hprob : μ.total = 1)
    (T : ℕ → Ω → X) (hT : ∀ k, Measurable (T k))
    (hMap : ∀ k, ν.map (T k) (hT k) = μ)
    (hind : ∀ i j, i ≠ j → CutEventIndependent ν (hT i) (hT j))
    (em : ∀ P : Prop, P ∨ ¬ P) :
    ν.value (finiteValueStrongLawBadSet em μ hf hfm T)
      (measurableSet_finiteValueStrongLawBadSet em μ hf hfm T hT) = 0 ∧
      ∀ ω ∉ finiteValueStrongLawBadSet em μ hf hfm T,
        CutConvergesTo (cutAverage (fun i => f (T i ω))) (finiteValue em μ f hf hFin) := by
  let hE := HasMeasurableCutLowerRays.integerTail em hfm
  let B (n : ℕ) := finiteIntegerTruncationRepresentation em μ hf hfm hE n
  let Sq (n : ℕ) := (B n).squareBounded
    (SimpleL1Representation.natCastCut_nonneg (n+1))
    (cutAbs_relationalIntegerTruncation_le f n hE em)
  apply cutAverage_almostSure_converges_of_boundedTruncations_on_compl
    ν hprob hf hfm hE em B Sq (finiteValue_nonnegative em μ hf hFin)
    (integral_finiteIntegerTruncation_converges em μ hf hfm hFin hE)
    (finiteValue_integerTail_small em μ hf hFin (integerTruncationEvent f) hE (fun _ _ h => h))
    (integerTruncation_weighted_variance_small_of_finiteValue em μ hprob hf hfm hFin hE B)
    T hT hMap hind

/-- Nonnegative scalar strong law from only measurability and finiteness of
the actual lower integral, with a supplied pairwise-independent sample law. -/
theorem cutAverage_almostSure_converges_of_pairwiseIndependent_finiteValue
    {μ : CutMeasure X} (ν : CutMeasure Ω) {f : X → C}
    (hf : ∀ x, 0 ≤ f x) (hfm : HasMeasurableCutLowerRays f)
    (hFin : HasFiniteValue μ f) (hprob : μ.total = 1)
    (T : ℕ → Ω → X) (hT : ∀ k, Measurable (T k))
    (hMap : ∀ k, ν.map (T k) (hT k) = μ)
    (hind : ∀ i j, i ≠ j → CutEventIndependent ν (hT i) (hT j))
    (em : ∀ P : Prop, P ∨ ¬ P) :
    ∃ bad : Set Ω, ∃ hbad : MeasurableSet bad, ν.value bad hbad = 0 ∧
      ∀ ω ∉ bad, CutConvergesTo (cutAverage (fun i => f (T i ω)))
        (finiteValue em μ f hf hFin) :=
  ⟨finiteValueStrongLawBadSet em μ hf hfm T,
    measurableSet_finiteValueStrongLawBadSet em μ hf hfm T hT,
    cutAverage_almostSure_converges_of_pairwiseIndependent_finiteValue_on_compl
      ν hf hfm hFin hprob T hT hMap hind em⟩

/-- A fixed countable family has a common measurable null exceptional set.
The union uses the explicitly defined bad events, not selected null witnesses. -/
theorem cutAverage_almostSure_converges_of_countable_finiteValues
    {μ : CutMeasure X} (ν : CutMeasure Ω) (f : ℕ → X → C)
    (hf : ∀ j x, 0 ≤ f j x) (hfm : ∀ j, HasMeasurableCutLowerRays (f j))
    (hFin : ∀ j, HasFiniteValue μ (f j)) (hprob : μ.total = 1)
    (T : ℕ → Ω → X) (hT : ∀ k, Measurable (T k))
    (hMap : ∀ k, ν.map (T k) (hT k) = μ)
    (hind : ∀ i j, i ≠ j → CutEventIndependent ν (hT i) (hT j))
    (em : ∀ P : Prop, P ∨ ¬ P) :
    ∃ bad : Set Ω, ∃ hbad : MeasurableSet bad, ν.value bad hbad = 0 ∧
      ∀ ω ∉ bad, ∀ j, CutConvergesTo (cutAverage (fun i => f j (T i ω)))
        (finiteValue em μ (f j) (hf j) (hFin j)) := by
  let E j := finiteValueStrongLawBadSet em μ (hf j) (hfm j) T
  have hE j : MeasurableSet (E j) := measurableSet_finiteValueStrongLawBadSet em μ (hf j) (hfm j) T hT
  have hLaw j := cutAverage_almostSure_converges_of_pairwiseIndependent_finiteValue_on_compl
    ν (hf j) (hfm j) (hFin j) hprob T hT hMap hind em
  have hUnion : MeasurableSet (⋃ j, E j) := MeasurableSpace.measurableSet_iUnion _ _ hE
  refine ⟨⋃ j, E j,hUnion,value_iUnion_zero_of_em em ν E hE (fun j => (hLaw j).1),?_⟩
  intro ω hω j
  exact (hLaw j).2 ω (fun hj => hω (Set.mem_iUnion.mpr ⟨j,hj⟩))

/-- Absolute integrability expressed entirely by the finite lower integral. -/
abbrev HasFiniteAbsoluteValue (μ : CutMeasure X) (f : X → C) : Prop :=
  HasFiniteValue μ (fun x => cutAbs (f x))

theorem hasFiniteValue_positivePart_of_absolute (μ : CutMeasure X) {f : X → C}
    (hFin : HasFiniteAbsoluteValue μ f) : HasFiniteValue μ (fun x => posPart (f x)) := by
  apply hasFiniteValue_mono μ hFin
  intro x
  exact le_add_of_nonneg_right (posPart_nonneg (-f x))

theorem hasFiniteValue_negativePart_of_absolute (μ : CutMeasure X) {f : X → C}
    (hFin : HasFiniteAbsoluteValue μ f) : HasFiniteValue μ (fun x => posPart (-f x)) := by
  apply hasFiniteValue_mono μ hFin
  intro x
  exact le_add_of_nonneg_left (posPart_nonneg (f x))

/-- The native signed finite integral is the difference of the two finite
nonnegative lower integrals. No signed representation is selected. -/
def signedFiniteValue (em : ∀ P : Prop, P ∨ ¬ P) (μ : CutMeasure X)
    (f : X → C) (hFin : HasFiniteAbsoluteValue μ f) : C :=
  finiteValue em μ (fun x => posPart (f x)) (fun x => posPart_nonneg (f x))
      (hasFiniteValue_positivePart_of_absolute μ hFin) -
    finiteValue em μ (fun x => posPart (-f x)) (fun x => posPart_nonneg (-f x))
      (hasFiniteValue_negativePart_of_absolute μ hFin)

/-- If a signed representation is already available, it has exactly the
native signed finite value. The representation is not an input of the SLLN. -/
theorem signedFiniteValue_eq_representation
    (em : ∀ P : Prop, P ∨ ¬ P) (μ : CutMeasure X) {f : X → C}
    (hfm : HasMeasurableCutLowerRays f) (hFin : HasFiniteAbsoluteValue μ f)
    (A : SimpleL1Representation μ f) : signedFiniteValue em μ f hFin = A.integral := by
  have hp := HasMeasurableCutLowerRays.thresholds em
    (HasMeasurableCutLowerRays.positivePart em hfm)
  have hn := HasMeasurableCutLowerRays.thresholds em
    (HasMeasurableCutLowerRays.positivePart em (HasMeasurableCutLowerRays.neg em hfm))
  unfold signedFiniteValue
  rw [finiteValue_eq_representation em μ _ hp A.positivePart _,
    finiteValue_eq_representation em μ _ hn A.negativePartOfEM _]
  exact A.integral_positivePart_sub_negativePartOfEM.symm

/-- A canonical signed exceptional event: the union of the positive and
negative part's canonical scalar bad events. -/
def signedFiniteValueStrongLawBadSet (em : ∀ P : Prop, P ∨ ¬ P) (μ : CutMeasure X)
    {f : X → C} (hfm : HasMeasurableCutLowerRays f) (T : ℕ → Ω → X) : Set Ω :=
  finiteValueStrongLawBadSet em μ (fun x => posPart_nonneg (f x))
      (HasMeasurableCutLowerRays.positivePart em hfm) T ∪
    finiteValueStrongLawBadSet em μ (fun x => posPart_nonneg (-f x))
      (HasMeasurableCutLowerRays.positivePart em (HasMeasurableCutLowerRays.neg em hfm)) T

theorem measurableSet_signedFiniteValueStrongLawBadSet
    (em : ∀ P : Prop, P ∨ ¬ P) (μ : CutMeasure X) {f : X → C}
    (hfm : HasMeasurableCutLowerRays f) (T : ℕ → Ω → X) (hT : ∀ k, Measurable (T k)) :
    MeasurableSet (signedFiniteValueStrongLawBadSet em μ hfm T) :=
  measurableSet_union
    (measurableSet_finiteValueStrongLawBadSet em μ (fun x => posPart_nonneg (f x))
      (HasMeasurableCutLowerRays.positivePart em hfm) T hT)
    (measurableSet_finiteValueStrongLawBadSet em μ (fun x => posPart_nonneg (-f x))
      (HasMeasurableCutLowerRays.positivePart em (HasMeasurableCutLowerRays.neg em hfm)) T hT)

private theorem finiteValue_converges_neg {a : ℕ → C} {m : C}
    (h : CutConvergesTo a m) : CutConvergesTo (fun n => -a n) (-m) := by
  apply cutConvergesTo_iff_dist.mpr
  intro ε hε
  obtain ⟨N,hN⟩ := cutConvergesTo_iff_dist.mp h ε hε
  refine ⟨N,fun n hn => ?_⟩
  change cutAbs (-a n - -m) ≤ q ε
  have he : -a n - -m = -(a n-m) := by abel
  rw [he,cutAbs_neg]
  exact hN n hn

/-- Signed scalar strong law from the finite lower integral of the absolute
value, on the complement of the canonical signed exceptional event. -/
theorem cutAverage_almostSure_converges_of_pairwiseIndependent_signedFiniteValue_on_compl
    {μ : CutMeasure X} (ν : CutMeasure Ω) {f : X → C}
    (hfm : HasMeasurableCutLowerRays f) (hFin : HasFiniteAbsoluteValue μ f)
    (hprob : μ.total = 1) (T : ℕ → Ω → X) (hT : ∀ k, Measurable (T k))
    (hMap : ∀ k, ν.map (T k) (hT k) = μ)
    (hind : ∀ i j, i ≠ j → CutEventIndependent ν (hT i) (hT j))
    (em : ∀ P : Prop, P ∨ ¬ P) :
    ν.value (signedFiniteValueStrongLawBadSet em μ hfm T)
      (measurableSet_signedFiniteValueStrongLawBadSet em μ hfm T hT) = 0 ∧
      ∀ ω ∉ signedFiniteValueStrongLawBadSet em μ hfm T,
        CutConvergesTo (cutAverage (fun i => f (T i ω))) (signedFiniteValue em μ f hFin) := by
  let hp := HasMeasurableCutLowerRays.positivePart em hfm
  let hn := HasMeasurableCutLowerRays.positivePart em (HasMeasurableCutLowerRays.neg em hfm)
  let E := finiteValueStrongLawBadSet em μ (fun x => posPart_nonneg (f x)) hp T
  let F := finiteValueStrongLawBadSet em μ (fun x => posPart_nonneg (-f x)) hn T
  have hE : MeasurableSet E := measurableSet_finiteValueStrongLawBadSet em μ
    (fun x => posPart_nonneg (f x)) hp T hT
  have hF : MeasurableSet F := measurableSet_finiteValueStrongLawBadSet em μ
    (fun x => posPart_nonneg (-f x)) hn T hT
  have hpos := cutAverage_almostSure_converges_of_pairwiseIndependent_finiteValue_on_compl
    ν (fun x => posPart_nonneg (f x)) hp (hasFiniteValue_positivePart_of_absolute μ hFin)
    hprob T hT hMap hind em
  have hneg := cutAverage_almostSure_converges_of_pairwiseIndependent_finiteValue_on_compl
    ν (fun x => posPart_nonneg (-f x)) hn (hasFiniteValue_negativePart_of_absolute μ hFin)
    hprob T hT hMap hind em
  refine ⟨value_union_zero_of_em em ν hE hF hpos.1 hneg.1,?_⟩
  intro ω hω
  have h := CutConvergesTo.add
    (hpos.2 ω (fun h => hω (Or.inl h)))
    (finiteValue_converges_neg (hneg.2 ω (fun h => hω (Or.inr h))))
  have hs : (fun n => cutAverage (fun i => posPart (f (T i ω))) n +
      -cutAverage (fun i => posPart (-f (T i ω))) n) = cutAverage (fun i => f (T i ω)) := by
    funext n
    rw [← sub_eq_add_neg,← cutAverage_sub]
    apply congrArg (fun u : ℕ → C => cutAverage u n)
    funext i
    rw [sub_eq_add_neg,posPart_add_neg_posPart_neg]
  rw [hs] at h
  simpa only [signedFiniteValue,sub_eq_add_neg] using h

/-- Signed scalar SLLN with a measurable null exceptional set, assuming only
the actual finite absolute lower moment and measurable scalar rays. -/
theorem cutAverage_almostSure_converges_of_pairwiseIndependent_signedFiniteValue
    {μ : CutMeasure X} (ν : CutMeasure Ω) {f : X → C}
    (hfm : HasMeasurableCutLowerRays f) (hFin : HasFiniteAbsoluteValue μ f)
    (hprob : μ.total = 1) (T : ℕ → Ω → X) (hT : ∀ k, Measurable (T k))
    (hMap : ∀ k, ν.map (T k) (hT k) = μ)
    (hind : ∀ i j, i ≠ j → CutEventIndependent ν (hT i) (hT j))
    (em : ∀ P : Prop, P ∨ ¬ P) :
    ∃ bad : Set Ω, ∃ hbad : MeasurableSet bad, ν.value bad hbad = 0 ∧
      ∀ ω ∉ bad, CutConvergesTo (cutAverage (fun i => f (T i ω)))
        (signedFiniteValue em μ f hFin) :=
  ⟨signedFiniteValueStrongLawBadSet em μ hfm T,
    measurableSet_signedFiniteValueStrongLawBadSet em μ hfm T hT,
    cutAverage_almostSure_converges_of_pairwiseIndependent_signedFiniteValue_on_compl
      ν hfm hFin hprob T hT hMap hind em⟩

/-- One canonical union gives simultaneous convergence for a supplied
countable family of absolutely integrable signed observables. -/
theorem cutAverage_almostSure_converges_of_countable_signedFiniteValues
    {μ : CutMeasure X} (ν : CutMeasure Ω) (f : ℕ → X → C)
    (hfm : ∀ j, HasMeasurableCutLowerRays (f j))
    (hFin : ∀ j, HasFiniteAbsoluteValue μ (f j)) (hprob : μ.total = 1)
    (T : ℕ → Ω → X) (hT : ∀ k, Measurable (T k))
    (hMap : ∀ k, ν.map (T k) (hT k) = μ)
    (hind : ∀ i j, i ≠ j → CutEventIndependent ν (hT i) (hT j))
    (em : ∀ P : Prop, P ∨ ¬ P) :
    ∃ bad : Set Ω, ∃ hbad : MeasurableSet bad, ν.value bad hbad = 0 ∧
      ∀ ω ∉ bad, ∀ j, CutConvergesTo (cutAverage (fun i => f j (T i ω)))
        (signedFiniteValue em μ (f j) (hFin j)) := by
  let E j := signedFiniteValueStrongLawBadSet em μ (hfm j) T
  have hE j : MeasurableSet (E j) := measurableSet_signedFiniteValueStrongLawBadSet em μ (hfm j) T hT
  have hLaw j := cutAverage_almostSure_converges_of_pairwiseIndependent_signedFiniteValue_on_compl
    ν (hfm j) (hFin j) hprob T hT hMap hind em
  have hUnion : MeasurableSet (⋃ j, E j) := MeasurableSpace.measurableSet_iUnion _ _ hE
  refine ⟨⋃ j, E j,hUnion,value_iUnion_zero_of_em em ν E hE (fun j => (hLaw j).1),?_⟩
  intro ω hω j
  exact (hLaw j).2 ω (fun hj => hω (Set.mem_iUnion.mpr ⟨j,hj⟩))

end PhiMeans.ChoiceFree.ExtendedCutIntegral
