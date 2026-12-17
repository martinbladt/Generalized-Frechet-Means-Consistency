module

public import PHI1Paper.FiniteIntegralCore
public import PHI1Paper.Native.ChoiceFreeCutFiniteAtomicIntegral
public import PHI1Paper.Native.ChoiceFreeCutMeasureLimitsOfEM
public import PHI1Paper.Native.ChoiceFreeCutBorelRadialObservables

@[expose] public section

namespace PhiMeans.ChoiceFree.ExtendedCutIntegral

open Set BracketedReal MeasureUniqueness
set_option autoImplicit false
local notation "C" => CutReal
local notation "Q" => ConstructiveRational
local notation "q" => (ofBase : Q → C)
private local instance : IsOrderedRing C := FiniteMeasurablePartition.cutOrderedRing
private local instance (priority := 2000) : IsOrderedRing Q :=
  BracketedReal.orderedRingOfStrictLinearOrder
private local instance (priority := 2000) : NoMaxOrder Q :=
  ⟨fun a => ⟨a + 1, lt_add_of_pos_right a ConstructiveRational.zero_lt_fraction_one⟩⟩
private local instance (priority := 2000) : AddLeftReflectLE C where
  le_of_add_le_add_left {a _ _} h := by
    have H := BracketedReal.add_le_add (le_rfl : -a ≤ -a) h
    simpa only [← _root_.add_assoc, neg_add_cancel, _root_.zero_add] using H
private local instance (priority := 2000) : AddRightReflectLE C where
  le_of_add_le_add_right {a _ _} h := by
    have H := BracketedReal.add_le_add h (le_rfl : -a ≤ -a)
    simpa only [_root_.add_assoc, add_neg_cancel, _root_.add_zero] using H

private theorem zero_positive_of_nonzero_of_em
    (em : ∀ P : Prop, P ∨ ¬ P) {z : C} (hz : 0 ≤ z) (hne : z ≠ 0) :
    HasPositiveLowerBound z := by
  rcases em (HasPositiveLowerBound z) with hpos | hnot
  · exact hpos
  · exact (hne (BracketedReal.le_antisymm
      (cut_le_zero_of_not_hasPositiveLowerBound hnot) hz)).elim

variable {X : Type*} [MeasurableSpace X]

/-- Markov's bound at the actual finite extended integral. -/
theorem finiteValue_markov (em : ∀ P : Prop, P ∨ ¬ P) (μ : CutMeasure X)
    {f : X → C} (hf : ∀ x, 0 ≤ f x) (hFin : HasFiniteValue μ f)
    {E : Set X} (hE : MeasurableSet E) {r : C} (hr : 0 ≤ r)
    (hLower : ∀ x ∈ E, r ≤ f x) :
    r * μ.value E hE ≤ finiteValue em μ f hf hFin := by
  let s := CutSimpleFunction.relationalIndicator em E hE r
  have hs : Minorant f s := by
    intro x
    rcases em (x ∈ E) with hx | hx
    · change 0 ≤ (CutSimpleFunction.relationalIndicator em E hE r).toFun x ∧
        (CutSimpleFunction.relationalIndicator em E hE r).toFun x ≤ f x
      rw [CutSimpleFunction.relationalIndicator_mem em E hE r hx]
      exact ⟨hr,hLower x hx⟩
    · change 0 ≤ (CutSimpleFunction.relationalIndicator em E hE r).toFun x ∧
        (CutSimpleFunction.relationalIndicator em E hE r).toFun x ≤ f x
      rw [CutSimpleFunction.relationalIndicator_not_mem em E hE r hx]
      exact ⟨le_rfl,hf x⟩
  have H := (finiteValue_spec em μ hf hFin).1 s hs
  rwa [CutSimpleFunction.relationalIndicator_integral] at H

/-- A positive threshold of a zero-integral observable is a null event. -/
theorem value_threshold_eq_zero_of_finiteValue_zero
    (em : ∀ P : Prop, P ∨ ¬ P) (μ : CutMeasure X)
    {f : X → C} (hf : ∀ x, 0 ≤ f x) (hm : HasMeasurableCutThresholds f)
    (hFin : HasFiniteValue μ f) (hZero : finiteValue em μ f hf hFin = 0)
    {r : Q} (hr : 0 < r) :
    μ.value {x | q r ≤ f x} (hm r) = 0 := by
  have H := finiteValue_markov em μ hf hFin (hm r) (ofBase_le_iff.mpr hr.le)
    (fun _ hx => hx)
  rw [hZero] at H
  apply BracketedReal.le_antisymm
  · apply le_of_cut_mul_le_mul_right (ofBase_hasPositiveLowerBound hr)
    rw [zero_mul,mul_comm]
    exact H
  · exact μ.nonnegative _ _

/-- A single canonical measurable null set contains precisely the nonzero
values. No sequence of exceptional-event witnesses is selected. -/
theorem finiteValue_zero_null_nonzero_set
    (em : ∀ P : Prop, P ∨ ¬ P) (μ : CutMeasure X)
    {f : X → C} (hf : ∀ x, 0 ≤ f x) (hm : HasMeasurableCutThresholds f)
    (hFin : HasFiniteValue μ f) (hZero : finiteValue em μ f hf hFin = 0) :
    ∃ hE : MeasurableSet {x | f x ≠ 0}, μ.value {x | f x ≠ 0} hE = 0 := by
  let E (n : ℕ) : Set X := {x | q (natReciprocal n) ≤ f x}
  have hE (n : ℕ) : MeasurableSet (E n) := hm _
  have he : (⋃ n, E n) = {x | f x ≠ 0} := by
    apply Set.ext
    intro x
    constructor
    · intro hx hzero
      obtain ⟨n,hn⟩ := Set.mem_iUnion.mp hx
      change q (natReciprocal n) ≤ f x at hn
      rw [hzero] at hn
      exact (not_le_of_gt (natReciprocal_pos n)) (ofBase_le_iff.mp hn)
    · intro hx
      obtain ⟨r,hr,hLower⟩ := zero_positive_of_nonzero_of_em em (hf x) hx
      obtain ⟨n,hn⟩ := exists_mul_natReciprocal_lt 1 hr
      have hnr : natReciprocal n ≤ r := by simpa only [one_mul] using (hn n le_rfl).le
      exact Set.mem_iUnion.mpr ⟨n,(ofBase_le_iff.mpr hnr).trans (ofBase_le_of_lower hLower)⟩
  have hUnion : MeasurableSet (⋃ n, E n) := MeasurableSpace.measurableSet_iUnion _ _ hE
  have hNull : μ.value (⋃ n, E n) hUnion = 0 :=
    value_iUnion_zero_of_em em μ E hE (fun n =>
      value_threshold_eq_zero_of_finiteValue_zero em μ hf hm hFin hZero (natReciprocal_pos n))
  have hTarget : MeasurableSet {x | f x ≠ 0} := he ▸ hUnion
  exact ⟨hTarget,(μ.value_congr he hUnion hTarget).symm.trans hNull⟩

theorem zero_one_nonnegative : (0 : C) ≤ 1 :=
  (ofBase_hasPositiveLowerBound ConstructiveRational.zero_lt_fraction_one).nonneg

/-- A probability concentrated at a single point is the actual constructed
Dirac measure, on the given sigma algebra. -/
theorem measure_eq_dirac_of_null_away (em : ∀ P : Prop, P ∨ ¬ P)
    (μ : CutMeasure X) (hProb : μ.total = 1) (p : X)
    {E : Set X} (hE : MeasurableSet E) (hNull : μ.value E hE = 0)
    (hAway : ∀ x, x ≠ p → x ∈ E) :
    μ = cutWeightedDirac em p 1 zero_one_nonnegative := by
  apply CutMeasure.eq_of_event_values
  intro A hA
  rcases em (p ∈ A) with hp | hp
  · rw [cutWeightedDirac_value_mem em p 1 zero_one_nonnegative A hA hp]
    have hAc : μ.value Aᶜ hA.compl = 0 := BracketedReal.le_antisymm
      ((value_le_subset_em em μ hA.compl hE (fun x hx =>
        hAway x (fun he => hx (he.symm ▸ hp)))).trans_eq hNull)
      (μ.nonnegative _ _)
    have H := μ.value_add_compl hA (fun x => em (x ∈ A))
    rw [hAc,_root_.add_zero,hProb] at H
    exact H
  · rw [cutWeightedDirac_value_not_mem em p 1 zero_one_nonnegative A hA hp]
    exact BracketedReal.le_antisymm
      ((value_le_subset_em em μ hA hE (fun x hx =>
        hAway x (fun he => hp (he ▸ hx)))).trans_eq hNull)
      (μ.nonnegative _ _)

/-- Zero expected loss characterizes the Dirac law whenever the observable
is nonnegative and vanishes at exactly one point. -/
theorem finiteValue_zero_iff_dirac
    (em : ∀ P : Prop, P ∨ ¬ P) (μ : CutMeasure X) (hProb : μ.total = 1)
    {f : X → C} (hf : ∀ x, 0 ≤ f x) (hm : HasMeasurableCutThresholds f)
    (hFin : HasFiniteValue μ f) (p : X) (hZeroSet : ∀ x, f x = 0 ↔ x = p) :
    finiteValue em μ f hf hFin = 0 ↔
      μ = cutWeightedDirac em p 1 zero_one_nonnegative := by
  constructor
  · intro hZero
    obtain ⟨hE,hNull⟩ := finiteValue_zero_null_nonzero_set em μ hf hm hFin hZero
    exact measure_eq_dirac_of_null_away em μ hProb p hE hNull
      (fun x hx hz => hx ((hZeroSet x).mp hz))
  · intro hDirac
    apply BracketedReal.le_antisymm
    · apply (finiteValue_spec em μ hf hFin).2
      intro s hs
      rw [hDirac,CutSimpleFunction.integral_cutWeightedDirac,one_mul]
      exact (hs p).2.trans_eq ((hZeroSet p).mpr rfl)
    · have H := (finiteValue_spec em μ hf hFin).1 (CutSimpleFunction.const 0)
        (fun x => ⟨le_rfl,hf x⟩)
      rwa [CutSimpleFunction.integral_const,zero_mul] at H

/-- The PHI1 zero-population-value/Dirac characterization at an arbitrary
centre, for the actual finite lower integral. -/
theorem radial_finiteValue_zero_iff_dirac
    (em : ∀ P : Prop, P ∨ ¬ P) (μ : CutMeasure X) (hProb : μ.total = 1)
    (d : DistanceData C X)
    (hBorel : ∀ U : Set X, @IsOpen X (cutDistanceTopology d) U → MeasurableSet U)
    (φ : C → C) (hc : HasNonnegativeCutChordConvexity φ) (h0 : φ 0 = 0)
    (hn : ∀ t, 0 ≤ t → 0 ≤ φ t)
    (hm : ∀ s t, 0 ≤ s → s ≤ t → φ s ≤ φ t)
    (hStrict : ∀ a b, 0 ≤ a → HasPositiveLowerBound (b-a) →
      HasPositiveLowerBound (φ b-φ a))
    (p : X) (hFin : HasFiniteValue μ (fun x => φ (d.dist p x))) :
    finiteValue em μ (fun x => φ (d.dist p x)) (fun x => hn _ (d.nonnegative p x)) hFin = 0 ↔
      μ = cutWeightedDirac em p 1 zero_one_nonnegative := by
  apply finiteValue_zero_iff_dirac em μ hProb (fun x => hn _ (d.nonnegative p x))
    (HasMeasurableCutLowerRays.thresholds em
      (measurableCutLowerRays_radial_convexLoss d hBorel p hc hn hm)) hFin p
  intro x
  constructor
  · intro hz
    have hd : d.dist p x = 0 := by
      apply BracketedReal.le_antisymm
      · apply cut_le_zero_of_not_hasPositiveLowerBound
        intro hPos
        have H := hStrict 0 (d.dist p x) le_rfl (by simpa only [sub_zero] using hPos)
        rw [h0,hz,sub_self] at H
        obtain ⟨r,hr,hLower⟩ := H
        exact (not_le_of_gt hr) (ofBase_le_iff.mp (ofBase_le_of_lower hLower))
      · exact d.nonnegative p x
    exact ((d.eq_zero_iff p x).mp hd).symm
  · intro hx
    subst x
    rw [(d.eq_zero_iff p p).mpr rfl,h0]

end PhiMeans.ChoiceFree.ExtendedCutIntegral
