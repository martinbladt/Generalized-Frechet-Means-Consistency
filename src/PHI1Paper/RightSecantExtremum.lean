module

public import PHI1Paper.CutSupremum
public import PHI1Paper.Native.ChoiceFreeCutConvexBalance

@[expose] public section

namespace PhiMeans.ChoiceFree

open Set BracketedReal

set_option autoImplicit false

local notation "C" => CutReal
local notation "Q" => ConstructiveRational
local notation "q" => (ofBase : Q → C)

private local instance (priority := 2000) : IsOrderedRing Q :=
  BracketedReal.orderedRingOfStrictLinearOrder
private local instance (priority := 2000) : AddLeftReflectLE Q where
  le_of_add_le_add_left h := IsOrderedCancelAddMonoid.le_of_add_le_add_left _ _ _ h
private local instance (priority := 2000) : AddRightReflectLE Q where
  le_of_add_le_add_right h := IsOrderedCancelAddMonoid.le_of_add_le_add_right _ _ _ h
private local instance : IsOrderedRing C := PHI1ACFree.CutScalars.orderedRing
private local instance (priority := 2000) : AddLeftReflectLE C where
  le_of_add_le_add_left {a _ _} h := by
    have H := BracketedReal.add_le_add (le_rfl : -a ≤ -a) h
    simpa only [← _root_.add_assoc, neg_add_cancel, _root_.zero_add] using H
private local instance (priority := 2000) : AddRightReflectLE C where
  le_of_add_le_add_right {a _ _} h := by
    have H := BracketedReal.add_le_add h (le_rfl : -a ≤ -a)
    simpa only [_root_.add_assoc, add_neg_cancel, _root_.add_zero] using H

private theorem rightGrowth_one_pos : HasPositiveLowerBound (1 : C) :=
  ofBase_hasPositiveLowerBound ConstructiveRational.zero_lt_fraction_one

private theorem rightGrowth_abs_nonneg {x : C} (h : 0 ≤ x) : cutAbs x = x := by
  rw [cutAbs, posPart_of_nonneg h, posPart_of_nonpos (neg_nonpos.mpr h), _root_.add_zero]

/-- The right derivative, with a positive rational modulus and only
nonnegative increments. -/
def HasRightCutScalarDerivativeAt (φ : C → C) (v x : C) : Prop :=
  ∀ ε : Q, 0 < ε → ∃ δ : Q, 0 < δ ∧ ∀ h : C, 0 ≤ h → h ≤ q δ →
    cutAbs (φ (x + h) - φ x - v * h) ≤ q ε * h

private theorem rightGrowth_secant_nonneg {φ : C → C}
    (hMon : ∀ a b, 0 ≤ a → a ≤ b → φ a ≤ φ b) {x : C} (hx : 0 ≤ x)
    {s : C} (hs : s ∈ cutRightSecantSlopes φ x) : 0 ≤ s := by
  obtain ⟨t, ht, rfl⟩ := hs
  apply le_of_cut_mul_le_mul_right ht
  rw [zero_mul, cutSecantSlope_mul]
  exact sub_nonneg.mpr (hMon x t hx (sub_nonneg.mp ht.nonneg))

theorem rightGrowth_negSecants_nonempty (φ : C → C) (x : C) :
    ∃ r : C, -r ∈ cutRightSecantSlopes φ x := by
  have hOne : HasPositiveLowerBound ((x + 1) - x) := by
    rw [add_sub_cancel_left]
    exact rightGrowth_one_pos
  refine ⟨-(cutSecantSlope φ x (x + 1) hOne), x + 1, hOne, ?_⟩
  exact neg_neg _

theorem rightGrowth_negSecants_bounded {φ : C → C}
    (hMon : ∀ a b, 0 ≤ a → a ≤ b → φ a ≤ φ b) {x : C} (hx : 0 ≤ x) :
    ∃ B : C, ∀ r : C, -r ∈ cutRightSecantSlopes φ x → r ≤ B :=
  ⟨0, fun r hr => neg_nonneg.mp (rightGrowth_secant_nonneg hMon hx hr)⟩

/-- The actual right derivative value as minus the supremum of the
negatives of the right secant slopes. -/
def cutRightDerivativeOfMonotone (em : ∀ P : Prop, P ∨ ¬ P) (φ : C → C)
    (hMon : ∀ a b, 0 ≤ a → a ≤ b → φ a ≤ φ b) (x : C) (hx : 0 ≤ x) : C :=
  -cutSupOfBoundedEM em (fun r => -r ∈ cutRightSecantSlopes φ x)
    (rightGrowth_negSecants_nonempty φ x) (rightGrowth_negSecants_bounded hMon hx)

theorem cutRightDerivative_isGLB (em : ∀ P : Prop, P ∨ ¬ P) {φ : C → C}
    (hMon : ∀ a b, 0 ≤ a → a ≤ b → φ a ≤ φ b) (x : C) (hx : 0 ≤ x) :
    IsGLB (cutRightSecantSlopes φ x) (cutRightDerivativeOfMonotone em φ hMon x hx) := by
  unfold cutRightDerivativeOfMonotone
  have hSup := cutSupOfBoundedEM_spec em (fun r => -r ∈ cutRightSecantSlopes φ x)
    (rightGrowth_negSecants_nonempty φ x) (rightGrowth_negSecants_bounded hMon hx)
  constructor
  · intro s hs
    have h := neg_le_neg (hSup.1 (-s) (by rwa [neg_neg]))
    simpa only [neg_neg] using h
  · intro a ha
    have h : cutSupOfBoundedEM em (fun r => -r ∈ cutRightSecantSlopes φ x)
        (rightGrowth_negSecants_nonempty φ x) (rightGrowth_negSecants_bounded hMon hx) ≤ -a := by
      apply hSup.2
      intro r hr
      have hh := neg_le_neg (ha hr)
      simpa only [neg_neg] using hh
    have hh := neg_le_neg h
    simpa only [neg_neg] using hh

end PhiMeans.ChoiceFree
