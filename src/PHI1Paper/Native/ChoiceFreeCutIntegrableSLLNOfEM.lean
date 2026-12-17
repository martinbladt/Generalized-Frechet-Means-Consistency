module

public import PHI1Paper.Native.ChoiceFreeCutRelationalTruncation
public import PHI1Paper.Native.ChoiceFreeCutMeasureLimitsOfEM
public import PHI1Paper.Native.ChoiceFreeLocalizedBrackets
public import PHI1Paper.Native.ChoiceFreeSquareAverages
@[expose] public section

/-! # A represented scalar strong law without global event decisions

UNVERIFIED CANDIDATE. Port of the earlier audited strong law to relational
integer truncation and the proposition-level EM measure lemmas. Independence,
identical marginal laws, a supplied L¹ representation, and measurability of
the specified threshold and dyadic events remain explicit. No chosen
family of representations or null events is introduced by this theorem. -/
namespace PhiMeans.ChoiceFree

open Set BracketedReal MeasureUniqueness

private local instance (priority := 2000) : IsOrderedRing ConstructiveRational :=
  BracketedReal.orderedRingOfStrictLinearOrder
private local instance : IsOrderedRing CutReal := FiniteMeasurablePartition.cutOrderedRing

variable {X Ω : Type*} [MeasurableSpace X] [MeasurableSpace Ω]

namespace SimpleL1Representation

variable {μ : CutMeasure X} {f : X → CutReal}

/-- Markov with a relational indicator, rather than a membership decision. -/
theorem markovOfEM (A : SimpleL1Representation μ f) {E : Set X}
    (hE : MeasurableSet E) (em : ∀ P : Prop, P ∨ ¬ P) {r : CutReal}
    (hr : 0 ≤ r) (hTail : ∀ x ∈ E, r ≤ cutAbs (f x)) :
    r * μ.value E hE ≤ A.absolute.integral := by
  let I := CutSimpleFunction.relationalIndicator em E hE r
  have h : I.integral μ ≤ A.absolute.integral := by
    apply A.absolute.simple_integral_le (fun _ _ => cutAbs_nonneg _) I
    intro x
    rcases em (x ∈ E) with hx | hx
    · change (CutSimpleFunction.relationalIndicator em E hE r).toFun x ≤ cutAbs (f x)
      rw [CutSimpleFunction.relationalIndicator_mem em E hE r hx]
      exact hTail x hx
    · change (CutSimpleFunction.relationalIndicator em E hE r).toFun x ≤ cutAbs (f x)
      rw [CutSimpleFunction.relationalIndicator_not_mem em E hE r hx]
      exact cutAbs_nonneg _
  change (CutSimpleFunction.relationalIndicator em E hE r).integral μ ≤ A.absolute.integral at h
  rw [CutSimpleFunction.relationalIndicator_integral] at h
  exact h

end SimpleL1Representation

private theorem cutAbs_eq_self {x : CutReal} (hx : 0 ≤ x) : cutAbs x = x := by
  have hn : -x ≤ 0 := by
    have h := BracketedReal.add_le_add (BracketedReal.le_refl (-x)) hx
    rwa [_root_.add_zero, neg_add_cancel] at h
  rw [cutAbs, posPart_of_nonneg hx, posPart_of_nonpos hn, _root_.add_zero]

namespace SimpleL1Representation

variable {Ω : Type*} [MeasurableSpace Ω] {μ : CutMeasure Ω} {g : Ω → CutReal}

/-- Chebyshev's bound for an explicit representation of the squared deviation. The event may
be any measurable subset of the deviation event. -/
theorem chebyshevOfEM (S : SimpleL1Representation μ (fun ω => g ω ^ 2))
    {E : Set Ω} (hE : MeasurableSet E) (em : ∀ P : Prop, P ∨ ¬ P)
    {ε : ConstructiveRational} (hε : 0 < ε) (hTail : ∀ ω ∈ E, ofBase ε ≤ cutAbs (g ω)) :
    μ.value E hE ≤ ofBase (fieldInverse ε ^ 2) * S.integral := by
  have hn (ω : Ω) : 0 ≤ g ω ^ 2 := by
    rw [← FiniteMeasurablePartition.cutAbs_sq]
    exact pow_nonneg (cutAbs_nonneg _) _
  have he : S.absolute.integral = S.integral :=
    S.absolute.integral_congr_target S (fun ω => cutAbs_eq_self (hn ω))
  have hε₀ : (0 : CutReal) ≤ ofBase ε := ofBase_le_iff.mpr hε.le
  have hp : (0 : CutReal) ≤ ofBase (ε ^ 2) := ofBase_le_iff.mpr (pow_nonneg hε.le _)
  have h := S.markovOfEM hE em hp (fun ω hω => by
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
theorem dyadicDeviation_tails_of_secondMomentsOfEM {Ω : Type*} [MeasurableSpace Ω]
    (μ : CutMeasure Ω) (f : ℕ → Ω → CutReal) (target : ℕ → CutReal)
    (hmeas : ∀ s j k, MeasurableSet (dyadicAverageDeviation f target (natReciprocal s) j k))
    (em : ∀ P : Prop, P ∨ ¬ P)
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
  have h := (S j k).chebyshevOfEM (hmeas s j k) em
    (natReciprocal_pos s) (fun _ h => h)
  exact h.trans (mul_le_mul_of_nonneg_left (hS j k) hC)

theorem measurableSet_cutDyadicBadSetOfEM 
    (f : ℕ → Ω → CutReal) (target : ℕ → CutReal)
    (hmeas : ∀ s j k, MeasurableSet (dyadicAverageDeviation f target (natReciprocal s) j k))
    (em : ∀ P : Prop, P ∨ ¬ P) :
    MeasurableSet (cutDyadicBadSet f target) :=
  MeasurableSpace.measurableSet_iUnion _ _ (fun j =>
    MeasurableSpace.measurableSet_iUnion _ _ (fun s => measurable_infinitelyOften_of_em em _ (hmeas s j)))

/-- The canonical dyadic exceptional set is null, and averages converge on its complement. -/
theorem cutAverage_almostSure_converges_of_dyadic_tailsOfEM_on_compl 
    (μ : CutMeasure Ω) (f : ℕ → Ω → CutReal) (hf : ∀ i ω, 0 ≤ f i ω)
    (target : ℕ → CutReal) {center : CutReal} (hc : 0 ≤ center)
    (htarget : CutConvergesTo target center)
    (hmeas : ∀ s j k, MeasurableSet (dyadicAverageDeviation f target (natReciprocal s) j k))
    (em : ∀ P : Prop, P ∨ ¬ P)
    (htails : ∀ s j (ε : ConstructiveRational), 0 < ε → ∃ N : ℕ, ∀ n : ℕ,
      partialSum (fun k => μ.value (dyadicAverageDeviation f target (natReciprocal s) j (N + k))
        (hmeas s j (N + k))) n ≤ ofBase ε) :
    μ.value (cutDyadicBadSet f target) (measurableSet_cutDyadicBadSetOfEM f target hmeas em) = 0 ∧
      ∀ ω ∉ cutDyadicBadSet f target, CutConvergesTo (cutAverage (fun i => f i ω)) center := by
  let E j s := infinitelyOftenEvent (dyadicAverageDeviation f target (natReciprocal s) j)
  have hE (j s : ℕ) : MeasurableSet (E j s) :=
    measurable_infinitelyOften_of_em em _ (hmeas s j)
  have hzero (j s : ℕ) : μ.value (E j s) (hE j s) = 0 :=
    first_borelCantelli_of_em em μ _ (hmeas s j) (htails s j)
  let F j := ⋃ s, E j s
  have hF (j : ℕ) : MeasurableSet (F j) :=
    MeasurableSpace.measurableSet_iUnion _ _ (hE j)
  have hzeroF (j : ℕ) : μ.value (F j) (hF j) = 0 :=
    value_iUnion_zero_of_em em μ (E j) (hE j) (hzero j)
  refine ⟨?_, ?_⟩
  · exact value_iUnion_zero_of_em em μ F hF hzeroF
  intro ω hω
  apply cutAverage_converges_of_dyadic_multiples _ (fun i => hf i ω) hc
  intro j hj
  obtain ⟨j, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hj)
  intro ε hε
  let η := fieldRatio ε ((1 : ConstructiveRational) + 1)
  have hone : (0 : ConstructiveRational) < 1 := by decide
  have htwo : (0 : ConstructiveRational) < 1 + 1 := _root_.add_pos hone hone
  have hη : 0 < η := fieldRatio_pos hε htwo
  have hηε : η + η = ε := by
    simpa only [η, mul_add, mul_one] using fieldRatio_mul_cancel ε (1 + 1) htwo.ne'
  obtain ⟨s, hs⟩ := exists_mul_natReciprocal_lt 1 hη
  have hsη : natReciprocal s ≤ η :=
    (one_mul (natReciprocal s)).symm.le.trans (hs s (Nat.le_refl _)).le
  have hnot : ω ∉ E j s := fun h =>
    hω (Set.mem_iUnion.mpr ⟨j, Set.mem_iUnion.mpr ⟨s, h⟩⟩)
  obtain ⟨N, hN⟩ := eventually_not_mem_infinitelyOften_of_em em (dyadicAverageDeviation f target (natReciprocal s) j) hnot
  obtain ⟨A, hA⟩ := htarget η hη
  refine ⟨max N A, fun k hk => ?_⟩
  let n := (j + 1) * 2 ^ k
  have hn : A ≤ n := ((le_max_right N A).trans hk).trans (index_le_dyadic j k)
  have hδ : cutAbs (cutAverage (fun i => f i ω) n - target n) ≤ ofBase (natReciprocal s) :=
    FiniteMeasurablePartition.cut_le_of_not_ge (hN k ((le_max_left N A).trans hk))
  have hdist : (cutDistanceData (Q := ConstructiveRational)).dist
      (cutAverage (fun i => f i ω) n) (target n) ≤ ofBase η :=
    hδ.trans (ofBase_le_iff.mpr hsη)
  have he := (cutDistanceData_dist_le_iff (ofBase_le_iff.mpr hη.le)).mp hdist
  have hsum (x : CutReal) : (x + ofBase η) + ofBase η = x + ofBase ε := by
    rw [BracketedReal.add_assoc, ← ofBase_add, hηε]
  refine ⟨?_, ?_⟩
  · exact he.1.trans ((BracketedReal.add_le_add (hA n hn).1 (BracketedReal.le_refl _)).trans_eq (hsum _))
  · exact (hA n hn).2.trans ((BracketedReal.add_le_add he.2 (BracketedReal.le_refl _)).trans_eq (hsum _))

/-- Diagonal integer truncation of the observations before sampling averages. -/
def relationalTruncatedCutSamples (f : X → CutReal) (T : ℕ → Ω → X)
    (hE : ∀ k, MeasurableSet (integerTruncationEvent f k))
    (em : ∀ P : Prop, P ∨ ¬ P) : ℕ → Ω → CutReal :=
  fun k ω => relationalIntegerTruncation f k hE em (T k ω)

/-- Deterministic target for a sum of independent, individually truncated draws
from one integrable distribution. -/
def relationalTruncatedCutExpectedAverage {μ : CutMeasure X} {f : X → CutReal}
    (A : SimpleL1Representation μ f)
    (hE : ∀ k, MeasurableSet (integerTruncationEvent f k))
    (em : ∀ P : Prop, P ∨ ¬ P) : ℕ → CutReal :=
  cutAverage (fun k => (A.integerTruncateOfEM k hE em).integral)

theorem relationalTruncatedCutExpectedAverage_converges {μ : CutMeasure X} {f : X → CutReal}
    (A : SimpleL1Representation μ f)
    (hE : ∀ k, MeasurableSet (integerTruncationEvent f k))
    (em : ∀ P : Prop, P ∨ ¬ P) :
    CutConvergesTo (relationalTruncatedCutExpectedAverage A hE em) A.integral :=
  CutConvergesTo.cutAverage (A.integral_integerTruncateOfEM_converges hE em)

/-- The exceptional set for the integrable strong law. It depends only on the represented
marginal, the sample maps and the integer truncations. -/
def cutRelationalStrongLawBadSet {μ : CutMeasure X} {f : X → CutReal}
    (A : SimpleL1Representation μ f) (T : ℕ → Ω → X)
    (hE : ∀ k, MeasurableSet (integerTruncationEvent f k))
    (em : ∀ P : Prop, P ∨ ¬ P) : Set Ω :=
  cutDyadicBadSet (relationalTruncatedCutSamples f T hE em) (relationalTruncatedCutExpectedAverage A hE em) ∪
    infinitelyOftenEvent (fun k => (T k) ⁻¹' integerTruncationEvent f k)

theorem measurableSet_cutRelationalStrongLawBadSet {μ : CutMeasure X} {f : X → CutReal}
    (A : SimpleL1Representation μ f) (T : ℕ → Ω → X) (hT : ∀ k, Measurable (T k))
    (hE : ∀ k, MeasurableSet (integerTruncationEvent f k))
    (em : ∀ P : Prop, P ∨ ¬ P)
    (hmeas : ∀ s j k, MeasurableSet (dyadicAverageDeviation
      (relationalTruncatedCutSamples f T hE em) (relationalTruncatedCutExpectedAverage A hE em) (natReciprocal s) j k)) :
    MeasurableSet (cutRelationalStrongLawBadSet A T hE em) :=
  measurableSet_union (measurableSet_cutDyadicBadSetOfEM _ _ hmeas em)
    (measurable_infinitelyOften_of_em em _ (fun k => hT k (hE k)))

/-- The canonical strong-law exceptional set is null under the truncated dyadic tail bounds. -/
theorem cutAverage_almostSure_converges_of_relationalTruncated_dyadic_tails_on_compl
    {μ : CutMeasure X} (ν : CutMeasure Ω) {f : X → CutReal} (A : SimpleL1Representation μ f)
    (hf : ∀ x, 0 ≤ f x) (T : ℕ → Ω → X) (hT : ∀ k, Measurable (T k))
    (hMap : ∀ k, ν.map (T k) (hT k) = μ)
    (hE : ∀ k, MeasurableSet (integerTruncationEvent f k))
    (em : ∀ P : Prop, P ∨ ¬ P)
    (hmeas : ∀ s j k, MeasurableSet (dyadicAverageDeviation
      (relationalTruncatedCutSamples f T hE em) (relationalTruncatedCutExpectedAverage A hE em) (natReciprocal s) j k))
    (htails : ∀ s j (ε : ConstructiveRational), 0 < ε →
      ∃ N : ℕ, ∀ n : ℕ, partialSum (fun k => ν.value (dyadicAverageDeviation
        (relationalTruncatedCutSamples f T hE em) (relationalTruncatedCutExpectedAverage A hE em) (natReciprocal s) j (N + k))
        (hmeas s j (N + k))) n ≤ ofBase ε) :
    ν.value (cutRelationalStrongLawBadSet A T hE em) (measurableSet_cutRelationalStrongLawBadSet A T hT hE em hmeas) = 0 ∧
      ∀ ω ∉ cutRelationalStrongLawBadSet A T hE em, CutConvergesTo (cutAverage (fun i => f (T i ω))) A.integral := by
  have hnon (k : ℕ) (ω : Ω) : 0 ≤ relationalTruncatedCutSamples f T hE em k ω := by
    change 0 ≤ relationalIntegerTruncation f k hE em (T k ω)
    rcases em (T k ω ∈ integerTruncationEvent f k) with h | h
    · rw [relationalIntegerTruncation_of_mem f k hE em h]
    ·
      rw [relationalIntegerTruncation_of_not_mem f k hE em h]
      exact hf _
  let badD := cutDyadicBadSet (relationalTruncatedCutSamples f T hE em) (relationalTruncatedCutExpectedAverage A hE em)
  have hbadD : MeasurableSet badD := measurableSet_cutDyadicBadSetOfEM _ _ hmeas em
  obtain ⟨hzeroD, hconv⟩ := cutAverage_almostSure_converges_of_dyadic_tailsOfEM_on_compl
    ν (relationalTruncatedCutSamples f T hE em) hnon (relationalTruncatedCutExpectedAverage A hE em)
    (A.integral_nonneg hf) (relationalTruncatedCutExpectedAverage_converges A hE em) hmeas em htails
  let E k := (T k) ⁻¹' integerTruncationEvent f k
  have hpre (k : ℕ) : MeasurableSet (E k) := hT k (hE k)
  let badT := infinitelyOftenEvent E
  have hbadT : MeasurableSet badT := measurable_infinitelyOften_of_em em E hpre
  have hzeroT : ν.value badT hbadT = 0 :=
    first_borelCantelli_of_em em ν E hpre (diagonal_relationalIntegerTruncation_small A T hT hMap hE em)
  refine ⟨?_, ?_⟩
  · exact value_union_zero_of_em em ν hbadD hbadT hzeroD hzeroT
  · intro ω hω
    have hωD : ω ∉ badD := fun h => hω (Or.inl h)
    have hωT : ω ∉ badT := fun h => hω (Or.inr h)
    apply cutAverage_converges_of_eventually_eq _ (hconv ω hωD)
    obtain ⟨N, hN⟩ := eventually_not_mem_infinitelyOften_of_em em E hωT
    exact ⟨N, fun k hk => (relationalIntegerTruncation_of_not_mem f k hE em (hN k hk)).symm⟩

/-- The diagonal truncated observation minus its own deterministic mean. -/
def relationalTruncatedCutCenteredSamples {μ : CutMeasure X} {f : X → CutReal}
    (A : SimpleL1Representation μ f) (T : ℕ → Ω → X)
    (hE : ∀ k, MeasurableSet (integerTruncationEvent f k))
    (em : ∀ P : Prop, P ∨ ¬ P) : ℕ → Ω → CutReal :=
  fun k ω => relationalTruncatedCutSamples f T hE em k ω - (A.integerTruncateOfEM k hE em).integral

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
    (em : ∀ P : Prop, P ∨ ¬ P) (i : ℕ) :
    SimpleL1Representation ν (fun ω => relationalTruncatedCutCenteredSamples A T hE em i ω ^ 2) :=
  pullbackUnder (hT i) (hMap i) ((A.integerTruncateOfEM i hE em).centeredSquare
    (A.integerTruncateSquareOfEM i hE em))

/-- The canonical exceptional set under vanishing centered cross moments. -/
theorem cutAverage_almostSure_converges_of_integrable_centeredCross_zeroOfEM_on_compl
    {μ : CutMeasure X} (ν : CutMeasure Ω) {f : X → CutReal} (A : SimpleL1Representation μ f)
    (hprob : μ.total = 1) (hf : ∀ x, 0 ≤ f x)
    (T : ℕ → Ω → X) (hT : ∀ k, Measurable (T k))
    (hMap : ∀ k, ν.map (T k) (hT k) = μ)
    (hE : ∀ k, MeasurableSet (integerTruncationEvent f k))
    (em : ∀ P : Prop, P ∨ ¬ P)
    (cross : ∀ i j, i ≠ j → SimpleL1Representation ν (fun ω =>
      relationalTruncatedCutCenteredSamples A T hE em i ω * relationalTruncatedCutCenteredSamples A T hE em j ω))
    (hcross : ∀ i j hne, (cross i j hne).integral = 0)
    (hmeas : ∀ s j k, MeasurableSet (dyadicAverageDeviation
      (relationalTruncatedCutSamples f T hE em) (relationalTruncatedCutExpectedAverage A hE em) (natReciprocal s) j k)) :
    ν.value (cutRelationalStrongLawBadSet A T hE em) (measurableSet_cutRelationalStrongLawBadSet A T hT hE em hmeas) = 0 ∧
      ∀ ω ∉ cutRelationalStrongLawBadSet A T hE em, CutConvergesTo (cutAverage (fun i => f (T i ω))) A.integral := by
  let g := relationalTruncatedCutCenteredSamples A T hE em
  let P (i j : ℕ) : SimpleL1Representation ν (fun ω => g i ω * g j ω) :=
    if h : i = j then by
      subst j
      simpa only [pow_two] using truncatedCenteredSquareRep A T hT hMap hE em i
    else cross i j h
  have hP (i j : ℕ) (h : j < i) : (P i j).integral = 0 := by
    have hn : i ≠ j := (Nat.ne_of_lt h).symm
    simpa only [P, dif_neg hn] using hcross i j hn
  let v (i : ℕ) := ((A.integerTruncateOfEM i hE em).centeredSquare
    (A.integerTruncateSquareOfEM i hE em)).integral
  have hv (i : ℕ) : 0 ≤ v i := by
    apply SimpleL1Representation.integral_nonneg
    intro x
    rw [← FiniteMeasurablePartition.cutAbs_sq]
    exact pow_nonneg (cutAbs_nonneg _) _
  have hDiag (i : ℕ) : (P i i).integral = v i := by
    calc
      _ = (truncatedCenteredSquareRep A T hT hMap hE em i).integral :=
        SimpleL1Representation.integral_congr_target _ _ (fun ω => (pow_two (g i ω)).symm)
      _ = _ := integral_pullbackUnder (hT i) (hMap i) _
  let S (j k : ℕ) : SimpleL1Representation ν (fun ω =>
      (cutAverage (fun i => relationalTruncatedCutSamples f T hE em i ω) (dyadicSampleCount j k) -
        relationalTruncatedCutExpectedAverage A hE em (dyadicSampleCount j k)) ^ 2) := by
    have he (ω : Ω) : cutAverage (fun i => g i ω) (dyadicSampleCount j k) =
        cutAverage (fun i => relationalTruncatedCutSamples f T hE em i ω) (dyadicSampleCount j k) -
          relationalTruncatedCutExpectedAverage A hE em (dyadicSampleCount j k) := cutAverage_sub _ _ _
    exact (funext fun ω => congrArg (· ^ (2 : ℕ)) (he ω)) ▸
      SimpleL1Representation.finiteAverageSquare P (dyadicSampleCount j k)
  have hS (j k : ℕ) : (S j k).integral ≤ dyadicPrefixVariance v j k := by
    have hpow (d : ConstructiveRational) : (ofBase d : CutReal) ^ 2 = ofBase (d ^ 2) := by
      simp only [pow_two, ofBase_mul]
    have he : (S j k).integral =
        (SimpleL1Representation.finiteAverageSquare P (dyadicSampleCount j k)).integral :=
      SimpleL1Representation.integral_congr_target _ _ (fun ω =>
        congrArg (· ^ (2 : ℕ)) (cutAverage_sub
          (fun i => relationalTruncatedCutSamples f T hE em i ω)
          (fun i => (A.integerTruncateOfEM i hE em).integral) (dyadicSampleCount j k)).symm)
    rw [he, SimpleL1Representation.integral_finiteAverageSquare_of_cross_zero P hP,
      reciprocal_dyadicSampleCount, hpow, show (fun i => (P i i).integral) = v from funext hDiag]
    exact BracketedReal.le_refl _
  apply cutAverage_almostSure_converges_of_relationalTruncated_dyadic_tails_on_compl ν A hf T hT hMap hE em
    hmeas
  exact dyadicDeviation_tails_of_secondMomentsOfEM ν _ _ hmeas em hv
    (A.integerTruncateOfEM_weighted_variance_small hprob hE em) S hS

/-- Strong law for a represented nonnegative integrable marginal and
identically distributed samples. The pairwise centered products of the
diagonal truncations are required to be represented with integral zero.
This second-moment hypothesis is the only use of independence in the proof. -/
theorem cutAverage_almostSure_converges_of_integrable_centeredCross_zeroOfEM
    {μ : CutMeasure X} (ν : CutMeasure Ω) {f : X → CutReal} (A : SimpleL1Representation μ f)
    (hprob : μ.total = 1) (hf : ∀ x, 0 ≤ f x)
    (T : ℕ → Ω → X) (hT : ∀ k, Measurable (T k))
    (hMap : ∀ k, ν.map (T k) (hT k) = μ)
    (hE : ∀ k, MeasurableSet (integerTruncationEvent f k))
    (em : ∀ P : Prop, P ∨ ¬ P)
    (cross : ∀ i j, i ≠ j → SimpleL1Representation ν (fun ω =>
      relationalTruncatedCutCenteredSamples A T hE em i ω * relationalTruncatedCutCenteredSamples A T hE em j ω))
    (hcross : ∀ i j hne, (cross i j hne).integral = 0)
    (hmeas : ∀ s j k, MeasurableSet (dyadicAverageDeviation
      (relationalTruncatedCutSamples f T hE em) (relationalTruncatedCutExpectedAverage A hE em) (natReciprocal s) j k)) :
    ∃ (bad : Set Ω) (hbad : MeasurableSet bad), ν.value bad hbad = 0 ∧
      ∀ ω ∉ bad, CutConvergesTo (cutAverage (fun i => f (T i ω))) A.integral :=
  ⟨cutRelationalStrongLawBadSet A T hE em, measurableSet_cutRelationalStrongLawBadSet A T hT hE em hmeas,
    cutAverage_almostSure_converges_of_integrable_centeredCross_zeroOfEM_on_compl
      ν A hprob hf T hT hMap hE em cross hcross hmeas⟩

/-- Strong law for pairwise independent samples on the complement of the canonical exceptional set. -/
theorem cutAverage_almostSure_converges_of_pairwiseIndependent_integrableOfEM_on_compl
    {μ : CutMeasure X} (ν : CutMeasure Ω) {f : X → CutReal} (A : SimpleL1Representation μ f)
    (hprob : μ.total = 1) (hf : ∀ x, 0 ≤ f x)
    (T : ℕ → Ω → X) (hT : ∀ k, Measurable (T k))
    (hMap : ∀ k, ν.map (T k) (hT k) = μ)
    (hind : ∀ i j, i ≠ j → CutEventIndependent ν (hT i) (hT j))
    (hE : ∀ k, MeasurableSet (integerTruncationEvent f k))
    (em : ∀ P : Prop, P ∨ ¬ P)
    (hmeas : ∀ s j k, MeasurableSet (dyadicAverageDeviation
      (relationalTruncatedCutSamples f T hE em) (relationalTruncatedCutExpectedAverage A hE em) (natReciprocal s) j k)) :
    ν.value (cutRelationalStrongLawBadSet A T hE em) (measurableSet_cutRelationalStrongLawBadSet A T hT hE em hmeas) = 0 ∧
      ∀ ω ∉ cutRelationalStrongLawBadSet A T hE em, CutConvergesTo (cutAverage (fun i => f (T i ω))) A.integral := by
  let cross (i j : ℕ) (_ : i ≠ j) : SimpleL1Representation ν (fun ω =>
      relationalTruncatedCutCenteredSamples A T hE em i ω * relationalTruncatedCutCenteredSamples A T hE em j ω) :=
    (A.integerTruncateOfEM i hE em).centeredMulOfMaps (A.integerTruncateOfEM j hE em)
      (hMap i) (hMap j) (SimpleL1Representation.natCastCut_nonneg (i + 1))
      (SimpleL1Representation.natCastCut_nonneg (j + 1))
      (cutAbs_relationalIntegerTruncation_le f i hE em) (cutAbs_relationalIntegerTruncation_le f j hE em)
  have hcross (i j : ℕ) (hne : i ≠ j) : (cross i j hne).integral = 0 :=
    (A.integerTruncateOfEM i hE em).integral_centeredMulOfMaps_eq_zero (A.integerTruncateOfEM j hE em)
      (hMap i) (hMap j) hprob hprob (hind i j hne)
      (SimpleL1Representation.natCastCut_nonneg (i + 1))
      (SimpleL1Representation.natCastCut_nonneg (j + 1))
      (cutAbs_relationalIntegerTruncation_le f i hE em) (cutAbs_relationalIntegerTruncation_le f j hE em)
  exact cutAverage_almostSure_converges_of_integrable_centeredCross_zeroOfEM_on_compl
    ν A hprob hf T hT hMap hE em cross hcross hmeas

/-- Strong law for a represented nonnegative integrable marginal and
pairwise independent identically distributed sample maps. Independence is
the factorization of probabilities of pairs of measurable pullback events. -/
theorem cutAverage_almostSure_converges_of_pairwiseIndependent_integrableOfEM
    {μ : CutMeasure X} (ν : CutMeasure Ω) {f : X → CutReal} (A : SimpleL1Representation μ f)
    (hprob : μ.total = 1) (hf : ∀ x, 0 ≤ f x)
    (T : ℕ → Ω → X) (hT : ∀ k, Measurable (T k))
    (hMap : ∀ k, ν.map (T k) (hT k) = μ)
    (hind : ∀ i j, i ≠ j → CutEventIndependent ν (hT i) (hT j))
    (hE : ∀ k, MeasurableSet (integerTruncationEvent f k))
    (em : ∀ P : Prop, P ∨ ¬ P)
    (hmeas : ∀ s j k, MeasurableSet (dyadicAverageDeviation
      (relationalTruncatedCutSamples f T hE em) (relationalTruncatedCutExpectedAverage A hE em) (natReciprocal s) j k)) :
    ∃ (bad : Set Ω) (hbad : MeasurableSet bad), ν.value bad hbad = 0 ∧
      ∀ ω ∉ bad, CutConvergesTo (cutAverage (fun i => f (T i ω))) A.integral :=
  ⟨cutRelationalStrongLawBadSet A T hE em, measurableSet_cutRelationalStrongLawBadSet A T hT hE em hmeas,
    cutAverage_almostSure_converges_of_pairwiseIndependent_integrableOfEM_on_compl
      ν A hprob hf T hT hMap hind hE em hmeas⟩


namespace SimpleL1Representation

variable {μ : CutMeasure X} {f : X → CutReal}

/-- The nonnegative part of the negative of a represented observable. -/
def negativePartOfEM (A : SimpleL1Representation μ f) :
    SimpleL1Representation μ (fun x => posPart (-f x)) := by
  have h : (fun x => posPart ((-1 : CutReal) * f x)) = (fun x => posPart (-f x)) := by
    funext x
    apply congrArg posPart
    ring
  exact h ▸ (smul (-1) A).positivePart

/-- The signed mean is the difference of the two actual represented means. -/
theorem integral_positivePart_sub_negativePartOfEM (A : SimpleL1Representation μ f) :
    A.integral = A.positivePart.integral - A.negativePartOfEM.integral := by
  let B := A.positivePart.add (smul (-1) A.negativePartOfEM)
  have he : B.integral = A.integral := integral_congr_target B A (fun x => by
    change posPart (f x) + (-1 : CutReal) * posPart (-f x) = f x
    rw [show (-1 : CutReal) * posPart (-f x) = -posPart (-f x) by ring,
      posPart_add_neg_posPart_neg])
  rw [← he]
  change (A.positivePart.add (smul (-1) A.negativePartOfEM)).integral = _
  rw [integral_add, integral_smul]
  ring

end SimpleL1Representation

private theorem cutConvergesTo_neg_relational {f : ℕ → CutReal} {a : CutReal}
    (h : CutConvergesTo f a) : CutConvergesTo (fun n => -f n) (-a) := by
  apply cutConvergesTo_iff_dist.mpr
  intro ε hε
  obtain ⟨N,hN⟩ := cutConvergesTo_iff_dist.mp h ε hε
  refine ⟨N,fun n hn => ?_⟩
  change cutAbs (-f n - -a) ≤ ofBase ε
  have he : -f n - -a = -(f n - a) := by abel
  rw [he,cutAbs_neg]
  exact hN n hn

/-- Signed integrable strong law. All threshold and dyadic event measurability
is explicit, and the two canonical null events are combined by a finite union. -/
theorem cutAverage_almostSure_converges_of_pairwiseIndependent_signedIntegrableOfEM
    {μ : CutMeasure X} (ν : CutMeasure Ω) {f : X → CutReal} (A : SimpleL1Representation μ f)
    (hprob : μ.total = 1)
    (T : ℕ → Ω → X) (hT : ∀ k, Measurable (T k))
    (hMap : ∀ k, ν.map (T k) (hT k) = μ)
    (hind : ∀ i j, i ≠ j → CutEventIndependent ν (hT i) (hT j))
    (em : ∀ P : Prop, P ∨ ¬ P)
    (hEpos : ∀ k, MeasurableSet (integerTruncationEvent (fun x => posPart (f x)) k))
    (hEneg : ∀ k, MeasurableSet (integerTruncationEvent (fun x => posPart (-f x)) k))
    (hMpos : ∀ s j k, MeasurableSet (dyadicAverageDeviation
      (relationalTruncatedCutSamples (fun x => posPart (f x)) T hEpos em)
      (relationalTruncatedCutExpectedAverage A.positivePart hEpos em) (natReciprocal s) j k))
    (hMneg : ∀ s j k, MeasurableSet (dyadicAverageDeviation
      (relationalTruncatedCutSamples (fun x => posPart (-f x)) T hEneg em)
      (relationalTruncatedCutExpectedAverage A.negativePartOfEM hEneg em) (natReciprocal s) j k)) :
    ∃ (bad : Set Ω) (hbad : MeasurableSet bad), ν.value bad hbad = 0 ∧
      ∀ ω ∉ bad, CutConvergesTo (cutAverage (fun i => f (T i ω))) A.integral := by
  obtain ⟨E,hE,h0E,hpos⟩ := cutAverage_almostSure_converges_of_pairwiseIndependent_integrableOfEM
    ν A.positivePart hprob (fun x => posPart_nonneg (f x)) T hT hMap hind hEpos em hMpos
  obtain ⟨F,hF,h0F,hneg⟩ := cutAverage_almostSure_converges_of_pairwiseIndependent_integrableOfEM
    ν A.negativePartOfEM hprob (fun x => posPart_nonneg (-f x)) T hT hMap hind hEneg em hMneg
  refine ⟨E ∪ F, measurableSet_union hE hF, value_union_zero_of_em em ν hE hF h0E h0F, ?_⟩
  intro ω hω
  have hp := hpos ω (fun h => hω (Or.inl h))
  have hn := hneg ω (fun h => hω (Or.inr h))
  have h := CutConvergesTo.add hp (cutConvergesTo_neg_relational hn)
  have hs : (fun n => cutAverage (fun i => posPart (f (T i ω))) n +
      -cutAverage (fun i => posPart (-f (T i ω))) n) = cutAverage (fun i => f (T i ω)) := by
    funext n
    rw [← sub_eq_add_neg, ← cutAverage_sub]
    apply congrArg (fun u : ℕ → CutReal => cutAverage u n)
    funext i
    rw [sub_eq_add_neg, posPart_add_neg_posPart_neg]
  rw [hs, ← sub_eq_add_neg, ← A.integral_positivePart_sub_negativePartOfEM] at h
  exact h

end PhiMeans.ChoiceFree
