module

public import PHI1Paper.Native.ChoiceFreeCutConvexBalance
public import PHI1ACFree.Native.ChoiceFreeSimpleIntegralBounds

@[expose] public section

namespace PhiMeans.ChoiceFree
open Set BracketedReal
set_option autoImplicit false
local notation "C" => CutReal
local notation "Q" => ConstructiveRational
local notation "q" => (ofBase : Q → C)
private local instance (priority := 2000) : IsOrderedRing Q :=
  BracketedReal.orderedRingOfStrictLinearOrder
private local instance : IsOrderedRing C := FiniteMeasurablePartition.cutOrderedRing
private theorem one_positive : HasPositiveLowerBound (1 : C) :=
  ofBase_hasPositiveLowerBound ConstructiveRational.zero_lt_fraction_one

/-- One half as a bracketed cut. -/
def cutHalf : C := ofBase (natReciprocal 1)

theorem cutHalf_nonnegative : 0 ≤ cutHalf := ofBase_le_iff.mpr (natReciprocal_pos 1).le

private theorem rationalHalf_add_self : natReciprocal 1 + natReciprocal 1 = (1 : Q) := by
  have htwo : (((1 + 1 : ℕ) : Q)) = 1 + 1 := by decide
  simpa only [htwo, mul_add, mul_one] using natReciprocal_mul_cast 1

theorem cutHalf_add_self : cutHalf + cutHalf = 1 := by
  rw [cutHalf, ← ofBase_add, rationalHalf_add_self]
  rfl

theorem cutHalf_mul_add_self (x : C) : cutHalf * x + cutHalf * x = x := by
  rw [← add_mul, cutHalf_add_self, one_mul]

/-- Linear lower growth follows from convexity and the value at one. -/
theorem cutLoss_linear_lower {φ : C → C} (hφ : HasNonnegativeCutChordConvexity φ)
    (hφ0 : φ 0 = 0) {t : C} (ht : 1 ≤ t) :
    t * φ 1 ≤ φ t := by
  have ht' := one_positive.mono ht
  let r := cutRatio 1 t ht'
  have hrt : r * t = 1 := cutRatio_mul_cancel _ _ ht'
  have hr := cutRatio_positive one_positive ht'
  have hr₁ : r ≤ 1 := by
    apply le_of_cut_mul_le_mul_right ht'
    rwa [hrt, one_mul]
  have h := hφ 0 t r le_rfl ht'.nonneg hr.nonneg hr₁
  rw [mul_zero, BracketedReal.zero_add, hrt, hφ0, mul_zero, BracketedReal.zero_add] at h
  have hh := cut_mul_le_mul_right h ht'.nonneg
  rw [show (r * φ t) * t = (r * t) * φ t by ring, hrt, one_mul, mul_comm (φ 1)] at hh
  exact hh

/-- A nonnegative convex loss vanishing at zero is monotone on the
nonnegative ray under explicit EM. This discharges the monotonicity
input of the existing finite-secant Lipschitz estimate. -/
theorem cutLoss_monotone_of_convex_zero_of_em {φ : C → C}
    (hConvex : HasNonnegativeCutChordConvexity φ) (hZero : φ 0 = 0)
    (hNonnegative : ∀ t, 0 ≤ t → 0 ≤ φ t) (em : ∀ P : Prop, P ∨ ¬ P) :
    ∀ a b, 0 ≤ a → a ≤ b → φ a ≤ φ b := by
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
    have h := hConvex 0 b t le_rfl hb.nonneg ht₀ ht₁
    rw [mul_zero, BracketedReal.zero_add, htb, hZero, mul_zero, BracketedReal.zero_add] at h
    exact h.trans ((mul_le_mul_of_nonneg_right ht₁ (hNonnegative b hb.nonneg)).trans_eq (one_mul _))
  · have hb₀ : b = 0 := BracketedReal.le_antisymm
      (cut_le_zero_of_not_hasPositiveLowerBound hb) (ha.trans hab)
    have ha₀ : a = 0 := BracketedReal.le_antisymm (hab.trans_eq hb₀) ha
    rw [ha₀, hb₀]

/-- Multiplication by the explicit rational one-half. -/
def cutPopulationHalf (a : C) : C := q (natReciprocal 1) * a

theorem cutPopulationHalf_nonnegative {a : C} (ha : 0 ≤ a) :
    0 ≤ cutPopulationHalf a :=
  mul_nonneg (ofBase_le_iff.mpr (natReciprocal_pos 1).le) ha

theorem cutPopulationHalf_add_self (a : C) :
    cutPopulationHalf a + cutPopulationHalf a = a := by
  change q (natReciprocal 1)*a + q (natReciprocal 1)*a = a
  rw [← add_mul, ← ofBase_add,
    show natReciprocal 1 + natReciprocal 1 = (1 : Q) by decide]
  exact one_mul a

/-- Canonical integer closed ball; no selected cover or centre. -/
def cutIntegerClosedBall {X : Type*} (d : DistanceData C X) (z : X) (n : ℕ) : Set X :=
  {x | d.dist z x ≤ q ((n + 1 : ℕ) : Q)}

end PhiMeans.ChoiceFree
