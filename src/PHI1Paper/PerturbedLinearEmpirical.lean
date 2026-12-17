module

public import PHI1Paper.PerturbedLinearCounterexample
public import PHI1Paper.EmpiricalMeasure

@[expose] public section

/-! # Odd empirical prefixes of the perturbed-linear counterexample

The statements quantify over every Boolean endpoint sample. A canonical
finite count gives the criterion; oddness rules out equal counts. The
threshold for j depends only on the prefix length, not on the sample.
-/
namespace PhiMeans.ChoiceFree.PHI1
open Set BracketedReal ExtendedCutIntegral PHI1ACFree.CompactAnalysis
set_option autoImplicit false
local notation "C" => CutReal
local notation "Q" => ConstructiveRational
local notation "q" => (ofBase : Q → C)
private local instance : IsOrderedRing C := FiniteMeasurablePartition.cutOrderedRing
private local instance (priority := 2000) : IsOrderedRing Q :=
  BracketedReal.orderedRingOfStrictLinearOrder
private local instance (priority := 2000) : NoMaxOrder Q :=
  ⟨fun a => ⟨a+1,lt_add_of_pos_right a ConstructiveRational.zero_lt_fraction_one⟩⟩

def endpointLeftCount (b : ℕ → Bool) : ℕ → ℕ
  | 0 => 0
  | n+1 => endpointLeftCount b n+if b n then 1 else 0

def endpointRightCount (b : ℕ → Bool) : ℕ → ℕ
  | 0 => 0
  | n+1 => endpointRightCount b n+if b n then 0 else 1

def endpointSample (b : ℕ → Bool) (i : ℕ) : TwoPointInterval (1 : C) :=
  if b i then twoPointLeft exampleUnitPositive else twoPointRight exampleUnitPositive

theorem endpointCounts_sum (b : ℕ → Bool) (n : ℕ) :
    endpointLeftCount b n+endpointRightCount b n=n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    cases h : b n <;> simp only [endpointLeftCount,endpointRightCount,h,Bool.false_eq_true,
      if_false,if_true,Nat.add_zero] <;> omega

theorem endpointCounts_odd_ne (b : ℕ → Bool) (m : ℕ) :
    endpointLeftCount b (2*m+1) ≠ endpointRightCount b (2*m+1) := by
  have H := endpointCounts_sum b (2*m+1)
  omega

theorem endpointSample_partialSum (b : ℕ → Bool) (φ : C → C) (n : ℕ)
    (x : TwoPointInterval (1 : C)) :
    partialSum (fun i => φ ((twoPointIntervalMetric (1 : C)).dist x (endpointSample b i))) n =
      q (endpointLeftCount b n : Q)*φ x.1+
        q (endpointRightCount b n : Q)*φ (1-x.1) := by
  induction n with
  | zero =>
    change 0 = (0 : C)*φ x.1+(0 : C)*φ (1-x.1)
    rw [zero_mul,zero_mul,_root_.add_zero]
  | succ n ih =>
    change partialSum (fun i => φ ((twoPointIntervalMetric (1 : C)).dist x (endpointSample b i))) n+
      φ ((twoPointIntervalMetric (1 : C)).dist x (endpointSample b n)) = _
    rw [ih]
    cases h : b n
    · simp only [endpointSample,endpointLeftCount,endpointRightCount,h,Bool.false_eq_true,
        if_false,Nat.add_zero,Nat.cast_add,Nat.cast_one,ofBase_add]
      erw [twoPointInterval_dist_right exampleUnitPositive x]
      dsimp only [exampleUnitPositive]
      change _ = _+(_+1)*φ (1-x.1)
      ring
    · simp only [endpointSample,endpointLeftCount,endpointRightCount,h,if_true,
        Nat.add_zero,Nat.cast_add,Nat.cast_one,ofBase_add]
      erw [twoPointInterval_dist_left exampleUnitPositive x]
      change _ = (_+1)*φ x.1+_
      ring

def endpointCriterion (a b : C) (j : ℕ) (t : C) : C :=
  a*perturbedLinearLoss j t+b*perturbedLinearLoss j (1-t)

theorem endpointCriterion_reflect (a b : C) (j : ℕ) (t : C) :
    endpointCriterion b a j (1-t)=endpointCriterion a b j t := by
  unfold endpointCriterion perturbedLinearLoss
  ring

theorem endpointCriterion_left_gap (a b : C) (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hGap : 1 ≤ a-b) (j : ℕ)
    (hSmall : (1+1)*q (natReciprocal j)*(a+b) ≤ cutHalf)
    (t : C) (ht : 0 ≤ t) :
    cutHalf*t ≤ endpointCriterion a b j t-endpointCriterion a b j 0 := by
  let c := q (natReciprocal j)
  have hc : 0 ≤ c := ofBase_le_iff.mpr (natReciprocal_pos j).le
  have hTwo : (0 : C) ≤ 1+1 := _root_.add_nonneg exampleUnitPositive.2.nonneg exampleUnitPositive.2.nonneg
  have hB : (1+1)*c*b ≤ cutHalf :=
    (mul_le_mul_of_nonneg_left (le_add_of_nonneg_left ha) (mul_nonneg hTwo hc)).trans hSmall
  have hSlope : cutHalf ≤ a-b+c*((a+b)*t-(1+1)*b) := by
    have H := sub_le_sub hGap hB
    rw [example_half_complement] at H
    exact (H.trans (le_add_of_nonneg_right
      (mul_nonneg hc (mul_nonneg (_root_.add_nonneg ha hb) ht)))).trans_eq (by ring)
  exact (mul_le_mul_of_nonneg_right hSlope ht).trans_eq (by
    dsimp [endpointCriterion,perturbedLinearLoss,c]; ring)

theorem endpointCriterion_right_gap (a b : C) (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hGap : 1 ≤ b-a) (j : ℕ)
    (hSmall : (1+1)*q (natReciprocal j)*(a+b) ≤ cutHalf)
    (t : C) (ht : t ≤ 1) :
    cutHalf*(1-t) ≤ endpointCriterion a b j t-endpointCriterion a b j 1 := by
  have H := endpointCriterion_left_gap b a hb ha hGap j
    (by simpa only [_root_.add_comm b a] using hSmall) (1-t) (sub_nonneg.mpr ht)
  rw [endpointCriterion_reflect] at H
  have hZero : endpointCriterion b a j 0 = endpointCriterion a b j 1 := by
    simpa only [sub_self] using endpointCriterion_reflect a b j 1
  rwa [hZero] at H

theorem endpointCriterion_left_minimizer_iff (a b : C) (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hGap : 1 ≤ a-b) (j : ℕ)
    (hSmall : (1+1)*q (natReciprocal j)*(a+b) ≤ cutHalf)
    (x : TwoPointInterval (1 : C)) :
    (∀ y : TwoPointInterval (1 : C), endpointCriterion a b j x.1 ≤ endpointCriterion a b j y.1) ↔
      x = twoPointLeft exampleUnitPositive := by
  constructor
  · intro h
    have H := (endpointCriterion_left_gap a b ha hb hGap j hSmall x.1 x.2.1).trans
      (sub_nonpos.mpr (h (twoPointLeft exampleUnitPositive)))
    have hx : x.1 ≤ 0 := by
      apply le_of_cut_mul_le_mul_right example_half_positive
      rw [zero_mul,_root_.mul_comm]
      exact H
    exact Subtype.ext (BracketedReal.le_antisymm hx x.2.1)
  · rintro rfl y
    exact sub_nonneg.mp ((mul_nonneg cutHalf_nonnegative y.2.1).trans
      (endpointCriterion_left_gap a b ha hb hGap j hSmall y.1 y.2.1))

theorem endpointCriterion_right_minimizer_iff (a b : C) (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hGap : 1 ≤ b-a) (j : ℕ)
    (hSmall : (1+1)*q (natReciprocal j)*(a+b) ≤ cutHalf)
    (x : TwoPointInterval (1 : C)) :
    (∀ y : TwoPointInterval (1 : C), endpointCriterion a b j x.1 ≤ endpointCriterion a b j y.1) ↔
      x = twoPointRight exampleUnitPositive := by
  constructor
  · intro h
    have H := (endpointCriterion_right_gap a b ha hb hGap j hSmall x.1 x.2.2).trans
      (sub_nonpos.mpr (h (twoPointRight exampleUnitPositive)))
    have hx : 1-x.1 ≤ 0 := by
      apply le_of_cut_mul_le_mul_right example_half_positive
      rw [zero_mul,_root_.mul_comm]
      exact H
    exact Subtype.ext (BracketedReal.le_antisymm x.2.2 (sub_nonpos.mp hx))
  · rintro rfl y
    exact sub_nonneg.mp ((mul_nonneg cutHalf_nonnegative (sub_nonneg.mpr y.2.2)).trans
      (endpointCriterion_right_gap a b ha hb hGap j hSmall y.1 y.2.2))

theorem endpointSample_empiricalCost (b : ℕ → Bool) (j m : ℕ)
    (x : TwoPointInterval (1 : C)) :
    cutEmpiricalRadialCost (twoPointIntervalMetric (1 : C)) (perturbedLinearLoss j)
      (endpointSample b) (2*m+1) x =
      endpointCriterion (q (endpointLeftCount b (2*m+1) : Q))
        (q (endpointRightCount b (2*m+1) : Q)) j x.1*q (natReciprocal (2*m)) := by
  unfold cutEmpiricalRadialCost cutAverage
  rw [endpointSample_partialSum]
  rfl

theorem endpointSample_empirical_minimizer_iff (b : ℕ → Bool) (j m : ℕ)
    (x : TwoPointInterval (1 : C)) :
    (∀ y, cutEmpiricalRadialCost (twoPointIntervalMetric (1 : C)) (perturbedLinearLoss j)
      (endpointSample b) (2*m+1) x ≤
      cutEmpiricalRadialCost (twoPointIntervalMetric (1 : C)) (perturbedLinearLoss j)
        (endpointSample b) (2*m+1) y) ↔
    (∀ y : TwoPointInterval (1 : C),
      endpointCriterion (q (endpointLeftCount b (2*m+1) : Q))
        (q (endpointRightCount b (2*m+1) : Q)) j x.1 ≤
      endpointCriterion (q (endpointLeftCount b (2*m+1) : Q))
        (q (endpointRightCount b (2*m+1) : Q)) j y.1) := by
  constructor
  · intro h y
    have H := h y
    rw [endpointSample_empiricalCost,endpointSample_empiricalCost] at H
    exact le_of_cut_mul_le_mul_right (ofBase_hasPositiveLowerBound (natReciprocal_pos (2*m))) H
  · intro h y
    rw [endpointSample_empiricalCost,endpointSample_empiricalCost]
    exact mul_le_mul_of_nonneg_right (h y) (ofBase_le_iff.mpr (natReciprocal_pos (2*m)).le)

theorem endpoint_nat_gap {a b : ℕ} (h : b < a) : 1 ≤ q (a : Q)-q (b : Q) := by
  apply le_sub_iff_add_le.mpr
  have H := ofBase_le_iff.mpr (example_natCast_mono (Nat.succ_le_of_lt h))
  change q ((b+1 : ℕ) : Q) ≤ q (a : Q) at H
  rw [Nat.cast_add,Nat.cast_one,ofBase_add] at H
  exact (_root_.add_comm _ _).trans_le H

theorem endpointCounts_eventually_small (m : ℕ) :
    ∃ J : ℕ, ∀ j ≥ J, ∀ b : ℕ → Bool,
      (1+1)*q (natReciprocal j)*(q (endpointLeftCount b (2*m+1) : Q)+
        q (endpointRightCount b (2*m+1) : Q)) ≤ cutHalf := by
  obtain ⟨J,hJ⟩ := exists_mul_natReciprocal_lt (((1+1 : Q)*((2*m+1 : ℕ) : Q)))
    (natReciprocal_pos 1)
  refine ⟨J,fun j hj b => ?_⟩
  have hSum : q (endpointLeftCount b (2*m+1) : Q)+q (endpointRightCount b (2*m+1) : Q) =
      q ((2*m+1 : ℕ) : Q) := by
    rw [← ofBase_add,← Nat.cast_add,endpointCounts_sum]
  rw [hSum]
  calc
    _ = q (((1+1 : Q)*((2*m+1 : ℕ) : Q))*natReciprocal j) := by
      rw [ofBase_mul,ofBase_mul,ofBase_add]
      change (1+1)*q (natReciprocal j)*q ((2*m+1 : ℕ) : Q) =
        ((1+1)*q ((2*m+1 : ℕ) : Q))*q (natReciprocal j)
      ring
    _ ≤ q (natReciprocal 1) := ofBase_le_iff.mpr (hJ j hj).le

def endpointMajority (b : ℕ → Bool) (n : ℕ) : TwoPointInterval (1 : C) :=
  if endpointRightCount b n < endpointLeftCount b n
    then twoPointLeft exampleUnitPositive else twoPointRight exampleUnitPositive

/-- At every odd prefix length, every sufficiently late loss has a unique
empirical mean at the majority endpoint, uniformly over all samples. -/
theorem perturbedLinear_odd_prefix_empirical_minimizer :
    ∀ m : ℕ, ∃ J : ℕ, ∀ j ≥ J, ∀ b : ℕ → Bool, ∀ x : TwoPointInterval (1 : C),
      (∀ y, cutEmpiricalRadialCost (twoPointIntervalMetric (1 : C)) (perturbedLinearLoss j)
        (endpointSample b) (2*m+1) x ≤
        cutEmpiricalRadialCost (twoPointIntervalMetric (1 : C)) (perturbedLinearLoss j)
          (endpointSample b) (2*m+1) y) ↔ x = endpointMajority b (2*m+1) := by
  intro m
  obtain ⟨J,hJ⟩ := endpointCounts_eventually_small m
  refine ⟨J,fun j hj b x => ?_⟩
  rw [endpointSample_empirical_minimizer_iff]
  rcases Nat.lt_trichotomy (endpointRightCount b (2*m+1)) (endpointLeftCount b (2*m+1)) with h | h | h
  · rw [endpointMajority,if_pos h]
    exact endpointCriterion_left_minimizer_iff _ _ (example_nat_nonnegative _)
      (example_nat_nonnegative _) (endpoint_nat_gap h) j (hJ j hj b) x
  · exact (endpointCounts_odd_ne b m h.symm).elim
  · rw [endpointMajority,if_neg (Nat.not_lt_of_gt h)]
    exact endpointCriterion_right_minimizer_iff _ _ (example_nat_nonnegative _)
      (example_nat_nonnegative _) (endpoint_nat_gap h) j (hJ j hj b) x

theorem exampleUnitInterval_borelCompatible : BorelCompatible (twoPointIntervalMetric (1 : C)) :=
  fun U hU => MeasurableSpace.GenerateMeasurable.basic U hU

theorem endpointSample_radialMinimizer_iff (em : ∀ P : Prop, P ∨ ¬ P)
    (b : ℕ → Bool) (j n : ℕ) (x : TwoPointInterval (1 : C)) :
    x ∈ radialMinimizers (empiricalMeasure em (endpointSample b) n)
      (twoPointIntervalMetric (1 : C)) (perturbedLinearLoss j) ↔
    ∀ y, cutEmpiricalRadialCost (twoPointIntervalMetric (1 : C)) (perturbedLinearLoss j)
      (endpointSample b) n x ≤
      cutEmpiricalRadialCost (twoPointIntervalMetric (1 : C)) (perturbedLinearLoss j)
        (endpointSample b) n y := by
  rw [radialMinimizers_eq_finiteArgmin em _ _ _ (perturbedLinearLoss_admissible j).nonnegative
    (empiricalMeasure_radialFinite em (endpointSample b) n _ _)]
  have hEq := empiricalMeasure_objective_eq em (twoPointIntervalMetric (1 : C))
    exampleUnitInterval_borelCompatible _ (perturbedLinearLoss_admissible j) (endpointSample b) n
  change (x ∈ univ ∧ ∀ y ∈ univ,
    finiteObjective em _ _ _ (perturbedLinearLoss_admissible j)
      (empiricalMeasure_radialFinite em (endpointSample b) n _ _) x ≤
    finiteObjective em _ _ _ (perturbedLinearLoss_admissible j)
      (empiricalMeasure_radialFinite em (endpointSample b) n _ _) y) ↔ _
  rw [hEq]
  exact ⟨fun h y => h.2 y trivial,fun h => ⟨trivial,fun y _ => h y⟩⟩

theorem perturbedLinear_odd_prefix_actual_minimizers (em : ∀ P : Prop, P ∨ ¬ P) (m : ℕ) :
    ∃ J : ℕ, ∀ j ≥ J, ∀ b : ℕ → Bool,
      radialMinimizers (empiricalMeasure em (endpointSample b) (2*m+1))
        (twoPointIntervalMetric (1 : C)) (perturbedLinearLoss j) =
        {endpointMajority b (2*m+1)} := by
  obtain ⟨J,hJ⟩ := perturbedLinear_odd_prefix_empirical_minimizer m
  refine ⟨J,fun j hj b => ?_⟩
  ext x
  exact (endpointSample_radialMinimizer_iff em b j (2*m+1) x).trans (hJ j hj b x)

theorem endpointMajority_midpoint_distance (b : ℕ → Bool) (n : ℕ) :
    (twoPointIntervalMetric (1 : C)).dist (endpointMajority b n) exampleUnitMidpoint = cutHalf := by
  unfold endpointMajority
  split
  · rw [(twoPointIntervalMetric (1 : C)).symmetric]
    exact twoPointInterval_dist_left exampleUnitPositive exampleUnitMidpoint
  · rw [(twoPointIntervalMetric (1 : C)).symmetric]
    exact (twoPointInterval_dist_right exampleUnitPositive exampleUnitMidpoint).trans example_half_complement

theorem exampleUnitInterval_midpoint_distance_le (x : TwoPointInterval (1 : C)) :
    (twoPointIntervalMetric (1 : C)).dist x exampleUnitMidpoint ≤ cutHalf := by
  change cutAbs (x.1-cutHalf) ≤ cutHalf
  apply (cutAbs_le_iff cutHalf_nonnegative).mpr
  constructor
  · exact (sub_le_sub_right x.2.2 cutHalf).trans_eq example_half_complement
  · exact (show -(x.1-cutHalf)=cutHalf-x.1 by ring).trans_le (sub_le_self _ x.2.1)

def perturbedLinearMeanErrors (em : ∀ P : Prop, P ∨ ¬ P) (b : ℕ → Bool) (m : ℕ) : Set C :=
  {r | ∃ j : ℕ, ∃ x z : TwoPointInterval (1 : C),
    x ∈ radialMinimizers (empiricalMeasure em (endpointSample b) (2*m+1))
      (twoPointIntervalMetric (1 : C)) (perturbedLinearLoss j) ∧
    z ∈ radialMinimizers (exampleEqualEndpointProbability em)
      (twoPointIntervalMetric (1 : C)) (perturbedLinearLoss j) ∧
    r = (twoPointIntervalMetric (1 : C)).dist x z}

theorem perturbedLinearMeanErrors_contains_half (em : ∀ P : Prop, P ∨ ¬ P)
    (b : ℕ → Bool) (m : ℕ) : cutHalf ∈ perturbedLinearMeanErrors em b m := by
  obtain ⟨J,hJ⟩ := perturbedLinear_odd_prefix_actual_minimizers em m
  refine ⟨J,endpointMajority b (2*m+1),exampleUnitMidpoint,?_,?_,?_⟩
  · rw [hJ J le_rfl b]
    exact mem_singleton _
  · rw [perturbedLinear_population_minimizers em J]
    exact mem_singleton _
  · exact (endpointMajority_midpoint_distance b (2*m+1)).symm

theorem perturbedLinearMeanErrors_bounded (em : ∀ P : Prop, P ∨ ¬ P)
    (b : ℕ → Bool) (m : ℕ) : ∀ r ∈ perturbedLinearMeanErrors em b m, r ≤ cutHalf := by
  rintro r ⟨j,x,z,_,hz,rfl⟩
  rw [perturbedLinear_population_minimizers em j] at hz
  have hZ : z=exampleUnitMidpoint := hz
  rw [hZ]
  exact exampleUnitInterval_midpoint_distance_le x

/-- The literal supremum over all j and all actual empirical/population
minimizers, without a selected family of means. -/
def perturbedLinearUniformMeanError (em : ∀ P : Prop, P ∨ ¬ P) (b : ℕ → Bool) (m : ℕ) : C :=
  cutSupOfBoundedEM em (perturbedLinearMeanErrors em b m)
    ⟨cutHalf,perturbedLinearMeanErrors_contains_half em b m⟩
    ⟨cutHalf,perturbedLinearMeanErrors_bounded em b m⟩

/-- At each odd sample size, the actual uniform error equals one half.
Consequently this family cannot satisfy uniform consistency. -/
theorem perturbedLinear_odd_prefix_uniform_error (em : ∀ P : Prop, P ∨ ¬ P)
    (b : ℕ → Bool) (m : ℕ) : perturbedLinearUniformMeanError em b m = cutHalf := by
  have H := cutSupOfBoundedEM_spec em (perturbedLinearMeanErrors em b m)
    ⟨cutHalf,perturbedLinearMeanErrors_contains_half em b m⟩
    ⟨cutHalf,perturbedLinearMeanErrors_bounded em b m⟩
  exact BracketedReal.le_antisymm (H.2 cutHalf (perturbedLinearMeanErrors_bounded em b m))
    (H.1 cutHalf (perturbedLinearMeanErrors_contains_half em b m))

end PhiMeans.ChoiceFree.PHI1
