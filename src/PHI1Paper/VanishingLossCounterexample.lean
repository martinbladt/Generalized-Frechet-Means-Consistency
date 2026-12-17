module

public import PHI1Paper.PerturbedLinearCounterexample

@[expose] public section

/-! # The envelope-dominated sequence t/j whose limit is not admissible -/
namespace PhiMeans.ChoiceFree.PHI1
open Set BracketedReal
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

def vanishingLinearLoss (n : ℕ) (t : C) : C := q (natReciprocal n)*t

theorem vanishingLinearLoss_finiteGrowthLoss (n : ℕ) : FiniteGrowthLoss (vanishingLinearLoss n) :=
  linearLoss_finiteGrowthLoss.smul (ofBase_hasPositiveLowerBound (natReciprocal_pos n))

theorem vanishingLinearLoss_dominated (n : ℕ) (t : C) (ht : 0 ≤ t) :
    vanishingLinearLoss n t ≤ linearLoss t := by
  exact (mul_le_mul_of_nonneg_right (ofBase_le_iff.mpr (example_reciprocal_le_one n)) ht).trans_eq (one_mul _)

theorem vanishingLinearLoss_converges_zero : LossWindowConverges vanishingLinearLoss (fun _ => 0) := by
  intro B hB r hr
  obtain ⟨η,hη,hTol⟩ := UniformSimpleApproximation.exists_scalar_mul_tolerance B hr
  obtain ⟨N,hN⟩ := exists_mul_natReciprocal_lt (1 : Q) hη
  refine ⟨N,fun n hn t ht htB => ?_⟩
  have hCoeff : q (natReciprocal n) ≤ q η := ofBase_le_iff.mpr (by
    simpa only [one_mul] using (hN n hn).le)
  change cutAbs (q (natReciprocal n)*t-0) ≤ q r
  rw [sub_zero,example_abs_nonnegative (mul_nonneg (ofBase_le_iff.mpr (natReciprocal_pos n).le) ht)]
  calc
    _ ≤ q η*B := mul_le_mul hCoeff htB ht (ofBase_le_iff.mpr hη.le)
    _ = cutAbs B*q η := by rw [example_abs_nonnegative hB]; ring
    _ ≤ q r := hTol

theorem vanishingLinearFamily_with_zero_compact :
    HasLossOpenSubcovers.{u} (insert (fun _ : C => (0 : C)) (Set.range vanishingLinearLoss)) :=
  lossSequence_with_limit_compact _ _ vanishingLinearLoss_converges_zero

theorem zeroLoss_not_admissible : ¬ AdmissibleLoss (fun _ : C => (0 : C)) := by
  intro h
  have H := h.strictlyIncreasing 0 1 le_rfl (by
    rw [sub_zero]
    exact exampleUnitPositive.2)
  change HasPositiveLowerBound ((0 : C)-0) at H
  rw [sub_self] at H
  exact example_positive_not_nonpositive H le_rfl

end PhiMeans.ChoiceFree.PHI1
