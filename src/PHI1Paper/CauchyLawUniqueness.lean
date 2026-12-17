module

public import PHI1Paper.CauchyIntervalDensity
public import PHI1Paper.Native.ChoiceFreeRationalEnumeration
public import PHI1Paper.AtomlessCountableCover

@[expose] public section

/-! # Identification and existence boundary of the standard Cauchy law

The literal interval-density specification determines at most one Borel
probability. It is atomless, so its existence is not asserted in bare ZF.
-/

namespace PhiMeans.ChoiceFree.PHI1.Cauchy
open Set BracketedReal CutEuclidean MeasureUniqueness PHI1ACFree.CompactAnalysis
set_option autoImplicit false
local notation "C" => CutReal
local notation "Q" => ConstructiveRational
local notation "q" => (ofBase : Q → C)
private local instance : IsOrderedRing C := FiniteMeasurablePartition.cutOrderedRing
private local instance (priority := 2000) : IsOrderedRing Q :=
  BracketedReal.orderedRingOfStrictLinearOrder
private local instance (priority := 2000) : NoMaxOrder Q :=
  ⟨fun a => ⟨a+1,lt_add_of_pos_right a ConstructiveRational.zero_lt_fraction_one⟩⟩
private local instance (priority := 2500) : Nontrivial Q :=
  (inferInstance : IsStrictOrderedRing Q).toNontrivial
private local instance (priority := 3000) : DivisionCommMonoid Q := rationalDivisionCommMonoid
private local instance (priority := 3000) : NoZeroDivisors Q := rationalNoZeroDivisors
private local instance (priority := 2500) : AddLeftReflectLE Q where
  le_of_add_le_add_left h := IsOrderedCancelAddMonoid.le_of_add_le_add_left _ _ _ h
private local instance (priority := 2500) : AddRightReflectLE Q where
  le_of_add_le_add_right h := IsOrderedCancelAddMonoid.le_of_add_le_add_right _ _ _ h
private local instance (priority := 2500) : AddLeftReflectLE C where
  le_of_add_le_add_left {a _ _} h := by
    have H := BracketedReal.add_le_add (le_rfl : -a ≤ -a) h
    simpa only [← _root_.add_assoc,neg_add_cancel,_root_.zero_add] using H
private local instance (priority := 2500) : AddRightReflectLE C where
  le_of_add_le_add_right {a _ _} h := by
    have H := BracketedReal.add_le_add h (le_rfl : -a ≤ -a)
    simpa only [_root_.add_assoc,add_neg_cancel,_root_.add_zero] using H

theorem interval_empty {a b : Q} (hba : b ≤ a) : interval a b=∅ :=
  Set.ext (fun x => ⟨fun h => h.2 (x.downward hba h.1),fun h => h.elim⟩)

theorem interval_inter (a b c d : Q) :
    interval a b ∩ interval c d=interval (max a c) (min b d) := by
  apply Set.ext
  intro x
  have hl : x.lower (max a c) ↔ x.lower a ∧ x.lower c := by
    rcases le_total a c with h | h
    · rw [max_eq_right h]
      exact ⟨fun hx => ⟨x.downward h hx,hx⟩,And.right⟩
    · rw [max_eq_left h]
      exact ⟨fun hx => ⟨hx,x.downward h hx⟩,And.left⟩
  have hu : (¬x.lower (min b d)) ↔ (¬x.lower b) ∧ (¬x.lower d) := by
    rcases le_total b d with h | h
    · rw [min_eq_left h]
      exact ⟨fun hx => ⟨hx,fun hd => hx (x.downward h hd)⟩,And.left⟩
    · rw [min_eq_right h]
      exact ⟨fun hx => ⟨fun hb => hx (x.downward h hb),hx⟩,And.right⟩
  exact ⟨fun h => ⟨hl.mpr ⟨h.1.1,h.2.1⟩,hu.mpr ⟨h.1.2,h.2.2⟩⟩,
    fun h => ⟨⟨(hl.mp h.1).1,(hu.mp h.2).1⟩,⟨(hl.mp h.1).2,(hu.mp h.2).2⟩⟩⟩

def intervalGenerators : Set (Set C) := {E | ∃ a b : Q, E=interval a b}

theorem intervalGenerators_pi :
    ∀ E ∈ intervalGenerators, ∀ F ∈ intervalGenerators, E ∩ F ∈ intervalGenerators := by
  rintro E ⟨a,b,rfl⟩ F ⟨c,d,rfl⟩
  exact ⟨max a c,min b d,interval_inter a b c d⟩

def intervalAt (n : ℕ) : Set C :=
  let p := SquareIndexing.productAt SquareIndexing.rationalAt SquareIndexing.rationalAt n
  interval p.1 p.2

theorem intervalAt_surjective (a b : Q) : ∃ n, intervalAt n=interval a b := by
  obtain ⟨n,hn⟩ := SquareIndexing.productAt_surjective
    SquareIndexing.rationalAt_surjective SquareIndexing.rationalAt_surjective (a,b)
  exact ⟨n,by simp only [intervalAt,hn]⟩

theorem open_generated_by_intervals (em : ∀ P : Prop, P ∨ ¬P)
    (U : Set C) (hU : IsCutOpenIn cutDistanceData univ U) : generatedSigma intervalGenerators U := by
  apply generatedSigma_of_countable_subordinate em (G := intervalGenerators) intervalAt
    (fun n => ⟨_,_,rfl⟩)
  intro x hx
  obtain ⟨ε,hε,hBall⟩ := hU x (Set.mem_univ x) hx
  obtain ⟨a,b,ha,hb,hWidth⟩ := x.bracket hε
  obtain ⟨n,hn⟩ := intervalAt_surjective a b
  refine ⟨n,?_,?_⟩
  · rw [hn]
    exact ⟨ha,hb⟩
  intro y hy
  rw [hn] at hy
  apply hBall y (Set.mem_univ y)
  have hB : q b ≤ q a+q ε := by
    rw [← ofBase_add]
    exact ofBase_le_iff.mpr (by
      have H := (sub_lt_iff_lt_add.mp hWidth).le
      simpa only [_root_.add_comm] using H)
  apply (cutDistanceData_dist_le_iff (ofBase_le_iff.mpr hε.le)).mpr
  exact ⟨(le_ofBase_of_not_lower hb).trans (hB.trans
      (BracketedReal.add_le_add (ofBase_le_of_lower hy.1) le_rfl)),
    (le_ofBase_of_not_lower hy.2).trans (hB.trans
      (BracketedReal.add_le_add (ofBase_le_of_lower ha) le_rfl))⟩

theorem borel_generated_by_intervals (em : ∀ P : Prop, P ∨ ¬P) :
    letI : MeasurableSpace C := cutBorelSpace cutDistanceData
    ∀ E : Set C, MeasurableSet E → generatedSigma intervalGenerators E := by
  letI : MeasurableSpace C := cutBorelSpace cutDistanceData
  intro E hE
  change MeasurableSpace.GenerateMeasurable _ E at hE
  induction hE with
  | basic U hU =>
    apply open_generated_by_intervals em U
    intro x _ hx
    obtain ⟨r,hr,hBall⟩ := hU x hx
    exact ⟨r,hr,fun y _ hy => hBall y hy⟩
  | empty => exact (generatedSigma_closed intervalGenerators).empty
  | compl U _ ih => exact (generatedSigma_closed intervalGenerators).complement U ih
  | iUnion U _ ih => exact (generatedSigma_closed intervalGenerators).union U ih

section GeneralSigma
variable [MeasurableSpace C]

theorem standardLaws_agree_on_intervals (em : ∀ P : Prop, P ∨ ¬P)
    (hBorel : CutBorelMeasurable (cutDistanceData : DistanceData C C))
    (μ ν : CutMeasure C) (hμ : StandardLaw em hBorel μ) (hν : StandardLaw em hBorel ν)
    (a b : Q) :
    μ.value (interval a b) (interval_measurable em hBorel a b)=
      ν.value (interval a b) (interval_measurable em hBorel a b) := by
  by_cases hab : a < b
  · have H := (hμ.density a b hab).unique (hν.density a b hab)
    apply BracketedReal.le_antisymm
    · apply le_of_cut_mul_le_mul_right cutPi_positive
      simpa only [_root_.mul_comm] using H.le
    · apply le_of_cut_mul_le_mul_right cutPi_positive
      simpa only [_root_.mul_comm] using H.ge
  · have he := interval_empty (le_of_not_gt hab)
    exact (μ.value_congr he _ MeasurableSet.empty).trans
      (μ.value_empty.trans ((ν.value_congr he _ MeasurableSet.empty).trans ν.value_empty).symm)

theorem singleton_measurable (em : ∀ P : Prop, P ∨ ¬P)
    (hBorel : CutBorelMeasurable (cutDistanceData : DistanceData C C)) (x : C) :
    MeasurableSet ({x} : Set C) := by
  have hm := measurableSet_cutClosedBall_of_borel cutDistanceData em hBorel x 0
  have he : {y : C | cutDistanceData.dist x y ≤ q 0}={x} := by
    apply Set.ext
    intro y
    constructor
    · intro hy
      have hz : cutDistanceData.dist x y=0 :=
        BracketedReal.le_antisymm hy (cutDistanceData.nonnegative x y)
      exact ((cutDistanceData.eq_zero_iff x y).mp hz).symm
    · intro hy
      have he : y=x := hy
      subst y
      change cutDistanceData.dist x x ≤ 0
      rw [(cutDistanceData.eq_zero_iff x x).mpr rfl]
  exact he ▸ hm

theorem StandardLaw.atomless (em : ∀ P : Prop, P ∨ ¬P)
    (hBorel : CutBorelMeasurable (cutDistanceData : DistanceData C C))
    (μ : CutMeasure C) (hLaw : StandardLaw em hBorel μ) (x : C) :
    μ.value {x} (singleton_measurable em hBorel x)=0 := by
  have hzero : cutPi*μ.value {x} (singleton_measurable em hBorel x) ≤ 0 := by
    apply le_of_forall_le_add_ofBase
    intro ε hε
    obtain ⟨a,b,ha,hb,hWidth⟩ := x.bracket hε
    have hSub : ({x} : Set C) ⊆ interval a b := by
      intro y hy
      have he : y=x := hy
      subst y
      exact ⟨ha,hb⟩
    have H := mul_le_mul_of_nonneg_left
      (CutMeasure.value_le_subset_of_em em μ (singleton_measurable em hBorel x)
        (interval_measurable em hBorel a b) hSub) cutPi_positive.nonneg
    have H' := H.trans (interval_mass_upper em hBorel μ hLaw (x.lt_of_lower_of_not_lower ha hb))
    simpa only [BracketedReal.zero_add] using H'.trans (ofBase_le_iff.mpr hWidth.le)
  apply BracketedReal.le_antisymm
  · apply le_of_cut_mul_le_mul_right cutPi_positive
    simpa only [_root_.mul_comm,zero_mul,mul_zero] using hzero
  · exact μ.nonnegative _ _

theorem no_standardLaw_on_countable_union_of_countable
    (em : ∀ P : Prop, P ∨ ¬P)
    (hBorel : CutBorelMeasurable (cutDistanceData : DistanceData C C))
    (A : ℕ → Set C) (hA : ∀ n, MeasureBoundary.CountableByInjection (A n))
    (hCover : ∀ x : C, ∃ n, x ∈ A n) : ¬∃ μ : CutMeasure C, StandardLaw em hBorel μ := by
  rintro ⟨μ,hμ⟩
  exact MeasureBoundary.no_atomless_probability_of_countable_union_of_countable em
    (singleton_measurable em hBorel) A hA hCover
    ⟨μ,hμ.probability,StandardLaw.atomless em hBorel μ hμ⟩

end GeneralSigma

/-- The exact interval-density formula identifies one actual Borel law,
not merely a class of laws satisfying a selected tail condition. -/
theorem standardLaw_unique (em : ∀ P : Prop, P ∨ ¬P) :
    letI : MeasurableSpace C := cutBorelSpace cutDistanceData
    ∀ μ ν : CutMeasure C,
      StandardLaw em (cutBorelSpace_open_measurable cutDistanceData) μ →
      StandardLaw em (cutBorelSpace_open_measurable cutDistanceData) ν → μ=ν := by
  letI : MeasurableSpace C := cutBorelSpace cutDistanceData
  intro μ ν hμ hν
  apply CutMeasure.eq_of_event_values
  apply values_eq_of_piGenerator em μ ν (hμ.probability.trans hν.probability.symm)
    intervalGenerators intervalGenerators_pi
  · rintro E ⟨a,b,rfl⟩
    exact ⟨interval_measurable em (cutBorelSpace_open_measurable cutDistanceData) a b,
      standardLaws_agree_on_intervals em (cutBorelSpace_open_measurable cutDistanceData) μ ν hμ hν a b⟩
  · exact borel_generated_by_intervals em

end PhiMeans.ChoiceFree.PHI1.Cauchy
