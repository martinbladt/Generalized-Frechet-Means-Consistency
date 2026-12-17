module

public import PHI1Paper.Native.ChoiceFreeCutConvexBalance
public import PHI1ACFree.Native.ChoiceFreeCutExtendedEquivariance

@[expose] public section

namespace PhiMeans.ChoiceFree.PHI1

open Set BracketedReal ExtendedCutIntegral
set_option autoImplicit false

universe u
local notation "C" => CutReal
local notation "Q" => ConstructiveRational
local notation "q" => (ofBase : Q → C)

private local instance : IsOrderedRing C := FiniteMeasurablePartition.cutOrderedRing
private local instance (priority := 2000) : IsOrderedRing Q :=
  BracketedReal.orderedRingOfStrictLinearOrder
private local instance (priority := 2000) : NoMaxOrder Q :=
  ⟨fun a => ⟨a + 1, lt_add_of_pos_right a ConstructiveRational.zero_lt_fraction_one⟩⟩

private theorem one_positive : HasPositiveLowerBound (1 : C) :=
  ofBase_hasPositiveLowerBound ConstructiveRational.zero_lt_fraction_one

/-- The native form of PHI1's class Φ. Negative arguments of the total
function are irrelevant; all conditions concern the nonnegative ray. -/
structure AdmissibleLoss (φ : C → C) : Prop where
  convex : HasNonnegativeCutChordConvexity φ
  zero : φ 0 = 0
  nonnegative : ∀ t, 0 ≤ t → 0 ≤ φ t
  strictlyIncreasing : ∀ a b, 0 ≤ a → HasPositiveLowerBound (b-a) →
    HasPositiveLowerBound (φ b-φ a)

theorem AdmissibleLoss.monotone {φ : C → C} (hφ : AdmissibleLoss φ)
    (em : ∀ P : Prop, P ∨ ¬ P) : ∀ a b, 0 ≤ a → a ≤ b → φ a ≤ φ b := by
  intro a b ha hab
  rcases em (HasPositiveLowerBound b) with hb | hb
  · let t := cutRatio a b hb
    have htb : t * b = a := cutRatio_mul_cancel _ _ hb
    have ht₀ : 0 ≤ t := by
      apply le_of_cut_mul_le_mul_right hb
      rw [zero_mul, htb]
      exact ha
    have ht₁ : t ≤ 1 := by
      apply le_of_cut_mul_le_mul_right hb
      rw [one_mul, htb]
      exact hab
    have h := hφ.convex 0 b t le_rfl hb.nonneg ht₀ ht₁
    rw [mul_zero, BracketedReal.zero_add, htb, hφ.zero, mul_zero, BracketedReal.zero_add] at h
    exact h.trans ((mul_le_mul_of_nonneg_right ht₁ (hφ.nonnegative b hb.nonneg)).trans_eq (one_mul _))
  · have hb₀ : b = 0 := BracketedReal.le_antisymm
      (cut_le_zero_of_not_hasPositiveLowerBound hb) (ha.trans hab)
    have ha₀ : a = 0 := BracketedReal.le_antisymm (hab.trans_eq hb₀) ha
    rw [ha₀, hb₀]

theorem AdmissibleLoss.positiveAtOne {φ : C → C} (hφ : AdmissibleLoss φ) :
    HasPositiveLowerBound (φ 1) := by
  have H := hφ.strictlyIncreasing 0 1 le_rfl (by simpa only [sub_zero] using one_positive)
  simpa only [hφ.zero,sub_zero] using H


end PhiMeans.ChoiceFree.PHI1
