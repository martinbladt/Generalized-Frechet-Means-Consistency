module

public import PHI1Paper.LossSequenceCompact
public import PHI1Paper.TwoPointScaleInvariance

@[expose] public section

/-! # The actual perturbed-linear loss family and its population means -/
namespace PhiMeans.ChoiceFree.PHI1
open Set BracketedReal ExtendedCutIntegral PHI1ACFree.CompactAnalysis
set_option autoImplicit false
universe u
local notation "C" => CutReal
local notation "Q" => ConstructiveRational
local notation "q" => (ofBase : Q → C)
private local instance : IsOrderedRing C := FiniteMeasurablePartition.cutOrderedRing
private local instance (priority := 2000) : IsOrderedRing Q :=
  BracketedReal.orderedRingOfStrictLinearOrder
private local instance (priority := 2000) : NoMaxOrder Q :=
  ⟨fun a => ⟨a+1,lt_add_of_pos_right a ConstructiveRational.zero_lt_fraction_one⟩⟩

theorem example_abs_nonnegative {t : C} (ht : 0 ≤ t) : cutAbs t = t := by
  rw [cutAbs,posPart_of_nonneg ht,posPart_of_nonpos (neg_nonpos.mpr ht),_root_.add_zero]

theorem example_positive_not_nonpositive {t : C} (ht : HasPositiveLowerBound t) (h : t ≤ 0) : False := by
  obtain ⟨r,hr,hrT⟩ := ht
  exact (not_le_of_gt hr) (ofBase_le_iff.mp ((ofBase_le_of_lower hrT).trans h))

theorem example_eq_zero_of_square_nonpositive {t : C} (h : t*t ≤ 0) : t = 0 := by
  apply BracketedReal.le_antisymm
  · apply cut_le_zero_of_not_hasPositiveLowerBound
    intro ht
    exact example_positive_not_nonpositive (hasPositiveLowerBound_mul ht ht) h
  · apply neg_nonpos.mp
    apply cut_le_zero_of_not_hasPositiveLowerBound
    intro ht
    have H := hasPositiveLowerBound_mul ht ht
    have hNeg : (-t)*(-t) = t*t := by ring
    rw [hNeg] at H
    exact example_positive_not_nonpositive H h

def perturbedLinearLoss (n : ℕ) (t : C) : C := t+q (natReciprocal n)*(t*t)

theorem perturbedLinearLoss_admissible (n : ℕ) : AdmissibleLoss (perturbedLinearLoss n) :=
  linearLoss_admissible.add (squaredLoss_admissible.smul
    (ofBase_hasPositiveLowerBound (natReciprocal_pos n)))

theorem perturbedLinearLoss_finiteGrowthLoss (em : ∀ P : Prop, P ∨ ¬ P) (n : ℕ) :
    FiniteGrowthLoss (perturbedLinearLoss n) :=
  linearLoss_finiteGrowthLoss.add ((squaredLoss_finiteGrowthLoss em).smul
    (ofBase_hasPositiveLowerBound (natReciprocal_pos n)))

theorem perturbedLinearLoss_le_envelope (em : ∀ P : Prop, P ∨ ¬ P) (n : ℕ) (t : C) :
    perturbedLinearLoss n t ≤ t+t*t := by
  exact BracketedReal.add_le_add le_rfl ((mul_le_mul_of_nonneg_right
    (ofBase_le_iff.mpr (example_reciprocal_le_one n)) (example_square_nonnegative em t)).trans_eq (one_mul _))

theorem perturbedLinearLoss_converges_linear (em : ∀ P : Prop, P ∨ ¬ P) :
    LossWindowConverges perturbedLinearLoss linearLoss := by
  intro B hB r hr
  obtain ⟨η,hη,hTol⟩ := UniformSimpleApproximation.exists_scalar_mul_tolerance (B*B) hr
  obtain ⟨N,hN⟩ := exists_mul_natReciprocal_lt (1 : Q) hη
  refine ⟨N,fun n hn t ht htB => ?_⟩
  have hCoeff : q (natReciprocal n) ≤ q η := ofBase_le_iff.mpr (by
    simpa only [one_mul] using (hN n hn).le)
  have hSquare : t*t ≤ B*B := mul_le_mul htB htB ht hB
  change cutAbs ((t+q (natReciprocal n)*(t*t))-t) ≤ q r
  rw [show (t+q (natReciprocal n)*(t*t))-t = q (natReciprocal n)*(t*t) by ring,
    example_abs_nonnegative (mul_nonneg (ofBase_le_iff.mpr (natReciprocal_pos n).le)
      (example_square_nonnegative em t))]
  calc
    _ ≤ q η*(B*B) := mul_le_mul hCoeff hSquare (example_square_nonnegative em t)
      (ofBase_le_iff.mpr hη.le)
    _ = cutAbs (B*B)*q η := by rw [example_abs_nonnegative (mul_nonneg hB hB)]; ring
    _ ≤ q r := hTol

theorem perturbedLinearFamily_compact (em : ∀ P : Prop, P ∨ ¬ P) :
    HasLossOpenSubcovers.{u} (insert linearLoss (Set.range perturbedLinearLoss)) :=
  lossSequence_with_limit_compact _ _ (perturbedLinearLoss_converges_linear em)

theorem example_half_positive : HasPositiveLowerBound cutHalf :=
  ofBase_hasPositiveLowerBound (natReciprocal_pos 1)

theorem example_half_complement : 1-cutHalf = cutHalf := by
  rw [← cutHalf_add_self]
  ring

theorem example_half_le_one : cutHalf ≤ 1 :=
  (le_add_of_nonneg_right cutHalf_nonnegative).trans_eq cutHalf_add_self

def exampleUnitPositive : PositiveCut :=
  ⟨1,ofBase_hasPositiveLowerBound ConstructiveRational.zero_lt_fraction_one⟩
def exampleHalfPositive : PositiveCut := ⟨cutHalf,example_half_positive⟩
def exampleUnitMidpoint : TwoPointInterval (1 : C) :=
  ⟨cutHalf,cutHalf_nonnegative,example_half_le_one⟩

theorem example_half_complement_positive : HasPositiveLowerBound (1-exampleHalfPositive.1) := by
  change HasPositiveLowerBound (1-cutHalf)
  rw [example_half_complement]
  exact example_half_positive

def exampleEqualEndpointProbability (em : ∀ P : Prop, P ∨ ¬ P) :
    CutMeasure (TwoPointInterval (1 : C)) :=
  twoPointIntervalMeasure em exampleUnitPositive exampleHalfPositive example_half_complement_positive

theorem exampleEqualEndpointProbability_total (em : ∀ P : Prop, P ∨ ¬ P) :
    (exampleEqualEndpointProbability em).total = 1 :=
  twoPointIntervalMeasure_total em _ _ _

def perturbedEqualCriterion (n : ℕ) (t : C) : C :=
  cutHalf*perturbedLinearLoss n t+cutHalf*perturbedLinearLoss n (1-t)

theorem perturbedEqualCriterion_formula (n : ℕ) (t : C) :
    perturbedEqualCriterion n t = cutHalf+q (natReciprocal n)*(t*t-t+cutHalf) := by
  calc
    _ = cutHalf+q (natReciprocal n)*((cutHalf+cutHalf)*(t*t-t)+cutHalf) := by
      dsimp [perturbedEqualCriterion,perturbedLinearLoss]
      ring
    _ = _ := by rw [cutHalf_add_self,one_mul]

theorem perturbedEqualCriterion_gap (n : ℕ) (t : C) :
    perturbedEqualCriterion n t-perturbedEqualCriterion n cutHalf =
      q (natReciprocal n)*((t-cutHalf)*(t-cutHalf)) := by
  rw [perturbedEqualCriterion_formula,perturbedEqualCriterion_formula]
  calc
    _ = q (natReciprocal n)*((t-cutHalf)*(t-cutHalf))+
      q (natReciprocal n)*(cutHalf+cutHalf-1)*(t-cutHalf) := by ring
    _ = _ := by rw [cutHalf_add_self,sub_self,mul_zero,zero_mul,_root_.add_zero]

theorem perturbedEqualCriterion_minimizer_iff (em : ∀ P : Prop, P ∨ ¬ P) (n : ℕ) (t : C) :
    (∀ s : C, 0 ≤ s → s ≤ 1 → perturbedEqualCriterion n t ≤ perturbedEqualCriterion n s) ↔
      t = cutHalf := by
  constructor
  · intro h
    have H := sub_nonpos.mpr (h cutHalf cutHalf_nonnegative example_half_le_one)
    rw [perturbedEqualCriterion_gap] at H
    have hSquare : (t-cutHalf)*(t-cutHalf) ≤ 0 := by
      apply le_of_cut_mul_le_mul_right (ofBase_hasPositiveLowerBound (natReciprocal_pos n))
      rw [zero_mul,_root_.mul_comm]
      exact H
    exact sub_eq_zero.mp (example_eq_zero_of_square_nonpositive hSquare)
  · rintro rfl s _ _
    apply sub_nonneg.mp
    rw [perturbedEqualCriterion_gap]
    exact mul_nonneg (ofBase_le_iff.mpr (natReciprocal_pos n).le)
      (example_square_nonnegative em (s-cutHalf))

/-- The literal lower-integral minimizer set of the equally weighted endpoint law. -/
theorem perturbedLinear_population_minimizers (em : ∀ P : Prop, P ∨ ¬ P) (n : ℕ) :
    radialMinimizers (exampleEqualEndpointProbability em) (twoPointIntervalMetric (1 : C))
      (perturbedLinearLoss n) = {exampleUnitMidpoint} := by
  ext x
  refine (twoPointInterval_mem_iff_location em exampleUnitPositive exampleHalfPositive
    example_half_complement_positive _ (perturbedLinearLoss_admissible n).nonnegative x).trans ?_
  have hSum : x.1+(1-x.1)=1 := by ring
  change (∀ t, 0 ≤ t → t ≤ x.1+(1-x.1) →
    cutHalf*perturbedLinearLoss n x.1+(1-cutHalf)*perturbedLinearLoss n (1-x.1) ≤
      cutHalf*perturbedLinearLoss n t+(1-cutHalf)*perturbedLinearLoss n (x.1+(1-x.1)-t)) ↔
    x ∈ ({exampleUnitMidpoint} : Set _)
  rw [hSum,example_half_complement]
  change (∀ t, 0 ≤ t → t ≤ 1 → perturbedEqualCriterion n x.1 ≤ perturbedEqualCriterion n t) ↔ _
  rw [perturbedEqualCriterion_minimizer_iff em n x.1]
  exact ⟨fun h => Subtype.ext h,fun h => congrArg Subtype.val h⟩

/-- The limiting linear loss has every point of the actual unit interval as a mean. -/
theorem linear_population_minimizers (em : ∀ P : Prop, P ∨ ¬ P) :
    radialMinimizers (exampleEqualEndpointProbability em) (twoPointIntervalMetric (1 : C))
      linearLoss = Set.univ := by
  ext x
  constructor
  · intro _
    trivial
  · intro _
    apply (twoPointInterval_mem_iff_location em exampleUnitPositive exampleHalfPositive
      example_half_complement_positive _ linearLoss_admissible.nonnegative x).mpr
    intro t _ _
    change cutHalf*x.1+(1-cutHalf)*(1-x.1) ≤
      cutHalf*t+(1-cutHalf)*(x.1+(1-x.1)-t)
    rw [example_half_complement]
    exact le_of_eq (by ring)

end PhiMeans.ChoiceFree.PHI1
