module

public import PHI1Paper.CutSupremum
public import PHI1Paper.LossGrowth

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
private local instance (priority := 2000) : AddLeftReflectLE C where
  le_of_add_le_add_left {a _ _} h := by
    have H := BracketedReal.add_le_add (le_rfl : -a ≤ -a) h
    simpa only [← _root_.add_assoc, neg_add_cancel, _root_.zero_add] using H
private local instance (priority := 2000) : AddRightReflectLE C where
  le_of_add_le_add_right {a _ _} h := by
    have H := BracketedReal.add_le_add h (le_rfl : -a ≤ -a)
    simpa only [_root_.add_assoc, add_neg_cancel, _root_.add_zero] using H

private theorem characteristic_one_pos : HasPositiveLowerBound (1 : C) :=
  ofBase_hasPositiveLowerBound ConstructiveRational.zero_lt_fraction_one

theorem characteristic_denominator_pos {φ : C → C} {s x : C}
    (hNonnegative : ∀ t, 0 ≤ t → 0 ≤ φ t)
    (hLossS : HasPositiveLowerBound (φ s)) (hx : 0 ≤ x) :
    HasPositiveLowerBound (φ x + φ s) :=
  hLossS.mono (le_add_of_nonneg_left (hNonnegative x hx))

/-- The ratio at a given nonnegative argument. Positivity at the step
makes the denominator positive, including at the argument zero. -/
def cutStepGrowthRatio (φ : C → C) (s : C)
    (hNonnegative : ∀ t, 0 ≤ t → 0 ≤ φ t)
    (hLossS : HasPositiveLowerBound (φ s)) (x : C) (hx : 0 ≤ x) : C :=
  cutRatio (φ (x + s)) (φ x + φ s)
    (characteristic_denominator_pos hNonnegative hLossS hx)

def cutStepGrowthRatios (φ : C → C) (s : C)
    (hNonnegative : ∀ t, 0 ≤ t → 0 ≤ φ t)
    (hLossS : HasPositiveLowerBound (φ s)) : Set C :=
  {r | ∃ x : C, ∃ hx : 0 ≤ x, r = cutStepGrowthRatio φ s hNonnegative hLossS x hx}

private theorem characteristic_ratio_mul {φ : C → C} {s x : C}
    (hNonnegative : ∀ t, 0 ≤ t → 0 ≤ φ t)
    (hLossS : HasPositiveLowerBound (φ s)) (hx : 0 ≤ x) :
    cutStepGrowthRatio φ s hNonnegative hLossS x hx * (φ x + φ s) = φ (x + s) :=
  cutRatio_mul_cancel _ _ _

theorem characteristic_ratios_nonempty (φ : C → C) (s : C)
    (hNonnegative : ∀ t, 0 ≤ t → 0 ≤ φ t) (hLossS : HasPositiveLowerBound (φ s)) :
    ∃ r, r ∈ cutStepGrowthRatios φ s hNonnegative hLossS :=
  ⟨cutStepGrowthRatio φ s hNonnegative hLossS 0 le_rfl, 0, le_rfl, rfl⟩

theorem characteristic_ratios_bounded {φ : C → C} {s : C}
    (hNonnegative : ∀ t, 0 ≤ t → 0 ≤ φ t) (hLossS : HasPositiveLowerBound (φ s))
    (hGrowth : HasFiniteCutStepGrowth φ s) :
    ∃ B, ∀ r ∈ cutStepGrowthRatios φ s hNonnegative hLossS, r ≤ B := by
  obtain ⟨B, _, hB⟩ := hGrowth
  refine ⟨B, ?_⟩
  rintro r ⟨x, hx, rfl⟩
  apply le_of_cut_mul_le_mul_right (characteristic_denominator_pos hNonnegative hLossS hx)
  rw [characteristic_ratio_mul]
  exact hB x hx

/-- The actual finite growth characteristic, with explicit propositional
EM and no selected family of maximizers or approximating arguments. -/
def cutGrowthCharacteristic (em : ∀ P : Prop, P ∨ ¬ P) (φ : C → C) (s : C)
    (hNonnegative : ∀ t, 0 ≤ t → 0 ≤ φ t) (hLossS : HasPositiveLowerBound (φ s))
    (hGrowth : HasFiniteCutStepGrowth φ s) : C :=
  cutSupOfBoundedEM em (fun r => r ∈ cutStepGrowthRatios φ s hNonnegative hLossS)
    (characteristic_ratios_nonempty φ s hNonnegative hLossS)
    (characteristic_ratios_bounded hNonnegative hLossS hGrowth)

/-- The constructed characteristic is exactly the least upper bound of
all nonnegative-argument ratios. -/
theorem cutGrowthCharacteristic_isLUB (em : ∀ P : Prop, P ∨ ¬ P)
    (φ : C → C) (s : C) (hNonnegative : ∀ t, 0 ≤ t → 0 ≤ φ t)
    (hLossS : HasPositiveLowerBound (φ s)) (hGrowth : HasFiniteCutStepGrowth φ s) :
    IsLUB (cutStepGrowthRatios φ s hNonnegative hLossS)
      (cutGrowthCharacteristic em φ s hNonnegative hLossS hGrowth) :=
  cutSupOfBoundedEM_spec em (fun r => r ∈ cutStepGrowthRatios φ s hNonnegative hLossS)
    (characteristic_ratios_nonempty φ s hNonnegative hLossS)
    (characteristic_ratios_bounded hNonnegative hLossS hGrowth)

/-- A ratio bound is equivalent to the corresponding undivided step
bound. This identifies the characteristic with the exact manuscript ratio. -/
theorem cutStepGrowthRatio_le_iff {φ : C → C} {s x B : C}
    (hNonnegative : ∀ t, 0 ≤ t → 0 ≤ φ t)
    (hLossS : HasPositiveLowerBound (φ s)) (hx : 0 ≤ x) :
    cutStepGrowthRatio φ s hNonnegative hLossS x hx ≤ B ↔
      φ (x + s) ≤ B * (φ x + φ s) := by
  constructor
  · intro h
    exact (characteristic_ratio_mul hNonnegative hLossS hx).symm.trans_le
      (cut_mul_le_mul_right h (characteristic_denominator_pos hNonnegative hLossS hx).nonneg)
  · intro h
    apply le_of_cut_mul_le_mul_right (characteristic_denominator_pos hNonnegative hLossS hx)
    rwa [characteristic_ratio_mul]

private theorem characteristic_ratio_zero {φ : C → C} {s : C}
    (hZero : φ 0 = 0) (hNonnegative : ∀ t, 0 ≤ t → 0 ≤ φ t)
    (hLossS : HasPositiveLowerBound (φ s)) :
    cutStepGrowthRatio φ s hNonnegative hLossS 0 le_rfl = 1 := by
  have h := characteristic_ratio_mul hNonnegative hLossS (le_rfl : (0 : C) ≤ 0)
  rw [hZero, _root_.zero_add, _root_.zero_add] at h
  apply BracketedReal.le_antisymm
  · apply le_of_cut_mul_le_mul_right hLossS
    rw [h, one_mul]
  · apply le_of_cut_mul_le_mul_right hLossS
    rw [h, one_mul]

/-- The characteristic is at least one, because the ratio at zero is one. -/
theorem cutGrowthCharacteristic_ge_one (em : ∀ P : Prop, P ∨ ¬ P)
    {φ : C → C} {s : C} (hZero : φ 0 = 0)
    (hNonnegative : ∀ t, 0 ≤ t → 0 ≤ φ t) (hLossS : HasPositiveLowerBound (φ s))
    (hGrowth : HasFiniteCutStepGrowth φ s) :
    1 ≤ cutGrowthCharacteristic em φ s hNonnegative hLossS hGrowth := by
  have h := (cutGrowthCharacteristic_isLUB em φ s hNonnegative hLossS hGrowth).1
    (show cutStepGrowthRatio φ s hNonnegative hLossS 0 le_rfl ∈
      cutStepGrowthRatios φ s hNonnegative hLossS from ⟨0, le_rfl, rfl⟩)
  rwa [characteristic_ratio_zero hZero hNonnegative hLossS] at h

/-- Every step is bounded by the actual characteristic itself. -/
theorem cutGrowthCharacteristic_step (em : ∀ P : Prop, P ∨ ¬ P)
    {φ : C → C} {s : C} (hNonnegative : ∀ t, 0 ≤ t → 0 ≤ φ t)
    (hLossS : HasPositiveLowerBound (φ s)) (hGrowth : HasFiniteCutStepGrowth φ s)
    (x : C) (hx : 0 ≤ x) :
    φ (x + s) ≤ cutGrowthCharacteristic em φ s hNonnegative hLossS hGrowth * (φ x + φ s) :=
  (cutStepGrowthRatio_le_iff hNonnegative hLossS hx).mp
    ((cutGrowthCharacteristic_isLUB em φ s hNonnegative hLossS hGrowth).1 ⟨x, hx, rfl⟩)

/-- Any valid step coefficient bounds the actual characteristic. -/
theorem cutGrowthCharacteristic_le (em : ∀ P : Prop, P ∨ ¬ P)
    {φ : C → C} {s : C} (hNonnegative : ∀ t, 0 ≤ t → 0 ≤ φ t)
    (hLossS : HasPositiveLowerBound (φ s)) (hGrowth : HasFiniteCutStepGrowth φ s)
    {B : C} (hB : ∀ x, 0 ≤ x → φ (x + s) ≤ B * (φ x + φ s)) :
    cutGrowthCharacteristic em φ s hNonnegative hLossS hGrowth ≤ B := by
  apply (cutGrowthCharacteristic_isLUB em φ s hNonnegative hLossS hGrowth).2
  rintro r ⟨x, hx, rfl⟩
  exact (cutStepGrowthRatio_le_iff hNonnegative hLossS hx).mpr (hB x hx)

/-- Finiteness of the actual supremum is equivalent to a finite step
bound. The forward direction needs no supremum constructor or choice. -/
theorem hasFiniteCutStepGrowth_iff_has_characteristic_of_em
    (em : ∀ P : Prop, P ∨ ¬ P) {φ : C → C} {s : C} (hZero : φ 0 = 0)
    (hNonnegative : ∀ t, 0 ≤ t → 0 ≤ φ t) (hLossS : HasPositiveLowerBound (φ s)) :
    HasFiniteCutStepGrowth φ s ↔
      ∃ γ : C, IsLUB (cutStepGrowthRatios φ s hNonnegative hLossS) γ := by
  constructor
  · intro h
    exact ⟨cutGrowthCharacteristic em φ s hNonnegative hLossS h,
      cutGrowthCharacteristic_isLUB em φ s hNonnegative hLossS h⟩
  · rintro ⟨γ, hγ⟩
    have hOne := hγ.1 (show cutStepGrowthRatio φ s hNonnegative hLossS 0 le_rfl ∈
      cutStepGrowthRatios φ s hNonnegative hLossS from ⟨0, le_rfl, rfl⟩)
    rw [characteristic_ratio_zero hZero hNonnegative hLossS] at hOne
    exact ⟨γ, hOne, fun x hx =>
      (cutStepGrowthRatio_le_iff hNonnegative hLossS hx).mp (hγ.1 ⟨x, hx, rfl⟩)⟩

/-- The actual unit-step characteristic equals one exactly for a linear
convex loss. -/
theorem cutGrowthCharacteristic_eq_one_iff_linear
    (em : ∀ P : Prop, P ∨ ¬ P) {φ : C → C}
    (hConvex : HasNonnegativeCutChordConvexity φ) (hZero : φ 0 = 0)
    (hNonnegative : ∀ t, 0 ≤ t → 0 ≤ φ t) (hLossOne : HasPositiveLowerBound (φ 1))
    (hGrowth : HasFiniteCutStepGrowth φ 1) :
    cutGrowthCharacteristic em φ 1 hNonnegative hLossOne hGrowth = 1 ↔
      ∀ x, 0 ≤ x → φ x = x * φ 1 := by
  constructor
  · intro h
    apply cutLoss_linear_of_unitShiftOne hConvex hZero
    intro x hx
    have hStep := cutGrowthCharacteristic_step em hNonnegative hLossOne hGrowth x hx
    rwa [h, one_mul] at hStep
  · intro h
    apply BracketedReal.le_antisymm
    · apply cutGrowthCharacteristic_le em hNonnegative hLossOne hGrowth
      intro x hx
      rw [one_mul, h (x + 1) (BracketedReal.add_nonneg hx characteristic_one_pos.nonneg), h x hx]
      exact le_of_eq (by ring)
    · exact cutGrowthCharacteristic_ge_one em hZero hNonnegative hLossOne hGrowth

/-- PHI1's positive-step invariance stated for the existence of the actual
finite supremum of the ratios at either step. -/
theorem cutGrowthCharacteristic_exists_iff_step
    (em : ∀ P : Prop, P ∨ ¬ P) {φ : C → C} (hZero : φ 0 = 0)
    (hNonnegative : ∀ x, 0 ≤ x → 0 ≤ φ x)
    (hMon : ∀ x y, 0 ≤ x → x ≤ y → φ x ≤ φ y)
    {s t : C} (hs : HasPositiveLowerBound s) (ht : HasPositiveLowerBound t)
    (hLossS : HasPositiveLowerBound (φ s)) (hLossT : HasPositiveLowerBound (φ t)) :
    (∃ γ : C, IsLUB (cutStepGrowthRatios φ s hNonnegative hLossS) γ) ↔
      (∃ γ : C, IsLUB (cutStepGrowthRatios φ t hNonnegative hLossT) γ) :=
  (hasFiniteCutStepGrowth_iff_has_characteristic_of_em em hZero hNonnegative hLossS).symm.trans
    ((hasFiniteCutStepGrowth_iff hNonnegative hMon hs ht hLossS hLossT).trans
      (hasFiniteCutStepGrowth_iff_has_characteristic_of_em em hZero hNonnegative hLossT))

/-- The native exact version of `lemDifferences` (i) at the actual unit
characteristic. -/
theorem cutGrowthCharacteristic_increment_le
    (em : ∀ P : Prop, P ∨ ¬ P) {φ : C → C}
    (hConvex : HasNonnegativeCutChordConvexity φ)
    (hNonnegative : ∀ t, 0 ≤ t → 0 ≤ φ t) (hLossOne : HasPositiveLowerBound (φ 1))
    (hGrowth : HasFiniteCutStepGrowth φ 1) {x h : C}
    (hx : 0 ≤ x) (hh : 0 ≤ h) (hhOne : h ≤ 1) :
    let γ := cutGrowthCharacteristic em φ 1 hNonnegative hLossOne hGrowth
    φ (x + h) - φ x ≤ h * (γ * φ 1 + (γ - 1) * φ x) :=
  cutLoss_increment_le_of_unitGrowth hConvex
    (cutGrowthCharacteristic_step em hNonnegative hLossOne hGrowth) hx hh hhOne

/-- Positive scaling leaves every ratio unchanged. This is the exact
pointwise identity behind `gamma_(c phi) = gamma_phi`. -/
theorem cutStepGrowthRatio_smul {φ : C → C} {s c : C}
    (hc : HasPositiveLowerBound c)
    (hNonnegative : ∀ t, 0 ≤ t → 0 ≤ φ t) (hLossS : HasPositiveLowerBound (φ s))
    (x : C) (hx : 0 ≤ x) :
    cutStepGrowthRatio (fun t => c * φ t) s
      (fun t ht => mul_nonneg hc.nonneg (hNonnegative t ht))
      (hasPositiveLowerBound_mul hc hLossS) x hx =
        cutStepGrowthRatio φ s hNonnegative hLossS x hx := by
  have hDenom := characteristic_denominator_pos
    (fun t ht => mul_nonneg hc.nonneg (hNonnegative t ht))
    (hasPositiveLowerBound_mul hc hLossS) hx
  have hNew := characteristic_ratio_mul
    (fun t ht => mul_nonneg hc.nonneg (hNonnegative t ht))
    (hasPositiveLowerBound_mul hc hLossS) hx
  have hOld := characteristic_ratio_mul hNonnegative hLossS hx
  have hOldScaled : cutStepGrowthRatio φ s hNonnegative hLossS x hx *
      (c * φ x + c * φ s) = c * φ (x + s) := by
    calc
      _ = c * (cutStepGrowthRatio φ s hNonnegative hLossS x hx * (φ x + φ s)) := by ring
      _ = _ := by rw [hOld]
  apply BracketedReal.le_antisymm
  · apply le_of_cut_mul_le_mul_right hDenom
    rw [hNew, hOldScaled]
  · apply le_of_cut_mul_le_mul_right hDenom
    rw [hNew, hOldScaled]

/-- The actual supremum characteristic is invariant under positive
scaling of the loss, at every step. -/
theorem cutGrowthCharacteristic_smul (em : ∀ P : Prop, P ∨ ¬ P)
    {φ : C → C} {s c : C} (hc : HasPositiveLowerBound c)
    (hNonnegative : ∀ t, 0 ≤ t → 0 ≤ φ t) (hLossS : HasPositiveLowerBound (φ s))
    (hGrowth : HasFiniteCutStepGrowth φ s) :
    cutGrowthCharacteristic em (fun t => c * φ t) s
      (fun t ht => mul_nonneg hc.nonneg (hNonnegative t ht))
      (hasPositiveLowerBound_mul hc hLossS) (hGrowth.smul hc.nonneg) =
        cutGrowthCharacteristic em φ s hNonnegative hLossS hGrowth := by
  have hSets : cutStepGrowthRatios (fun t => c * φ t) s
      (fun t ht => mul_nonneg hc.nonneg (hNonnegative t ht))
      (hasPositiveLowerBound_mul hc hLossS) = cutStepGrowthRatios φ s hNonnegative hLossS := by
    apply Set.ext
    intro r
    constructor
    · rintro ⟨x, hx, hr⟩
      exact ⟨x, hx, hr.trans (cutStepGrowthRatio_smul hc hNonnegative hLossS x hx)⟩
    · rintro ⟨x, hx, hr⟩
      exact ⟨x, hx, hr.trans (cutStepGrowthRatio_smul hc hNonnegative hLossS x hx).symm⟩
  have hNew := cutGrowthCharacteristic_isLUB em (fun t => c * φ t) s
    (fun t ht => mul_nonneg hc.nonneg (hNonnegative t ht))
    (hasPositiveLowerBound_mul hc hLossS) (hGrowth.smul hc.nonneg)
  rw [hSets] at hNew
  have hOld := cutGrowthCharacteristic_isLUB em φ s hNonnegative hLossS hGrowth
  exact BracketedReal.le_antisymm (hNew.2 hOld.1) (hOld.2 hNew.1)

/-- The actual characteristic of a sum is bounded by the maximum of
its two actual characteristics. -/
theorem cutGrowthCharacteristic_add_le (em : ∀ P : Prop, P ∨ ¬ P)
    {φ ψ : C → C} {s : C} (hs : 0 ≤ s)
    (hφ : ∀ x, 0 ≤ x → 0 ≤ φ x) (hψ : ∀ x, 0 ≤ x → 0 ≤ ψ x)
    (hφs : HasPositiveLowerBound (φ s)) (hψs : HasPositiveLowerBound (ψ s))
    (hφGrowth : HasFiniteCutStepGrowth φ s) (hψGrowth : HasFiniteCutStepGrowth ψ s) :
    cutGrowthCharacteristic em (fun x => φ x + ψ x) s
      (fun x hx => BracketedReal.add_nonneg (hφ x hx) (hψ x hx))
      (hφs.mono (le_add_of_nonneg_right (hψ s hs)))
      (hφGrowth.add hs hφ hψ hψGrowth) ≤
        cutGrowthCharacteristic em φ s hφ hφs hφGrowth ⊔
          cutGrowthCharacteristic em ψ s hψ hψs hψGrowth := by
  let G := cutGrowthCharacteristic em φ s hφ hφs hφGrowth
  let H := cutGrowthCharacteristic em ψ s hψ hψs hψGrowth
  apply cutGrowthCharacteristic_le
  intro x hx
  have h₁ := cutGrowthCharacteristic_step em hφ hφs hφGrowth x hx
  have h₂ := cutGrowthCharacteristic_step em hψ hψs hψGrowth x hx
  have h₁' : G * (φ x + φ s) ≤ (G ⊔ H) * (φ x + φ s) :=
    cut_mul_le_mul_right le_sup_left (BracketedReal.add_nonneg (hφ x hx) (hφ s hs))
  have h₂' : H * (ψ x + ψ s) ≤ (G ⊔ H) * (ψ x + ψ s) :=
    cut_mul_le_mul_right le_sup_right (BracketedReal.add_nonneg (hψ x hx) (hψ s hs))
  exact (BracketedReal.add_le_add (h₁.trans h₁') (h₂.trans h₂')).trans_eq (by ring)

private theorem characteristic_cross_le_diagonal {φ ψ : C → C}
    (em : ∀ P : Prop, P ∨ ¬ P)
    (hφMon : ∀ x y, 0 ≤ x → x ≤ y → φ x ≤ φ y)
    (hψMon : ∀ x y, 0 ≤ x → x ≤ y → ψ x ≤ ψ y)
    {x s : C} (hx : 0 ≤ x) (hs : 0 ≤ s) :
    φ x * ψ s + φ s * ψ x ≤ φ x * ψ x + φ s * ψ s := by
  apply sub_nonneg.mp
  rcases em (HasPositiveLowerBound (x - s)) with h | h
  · have hsx : s ≤ x := sub_nonneg.mp h.nonneg
    have hProduct := mul_nonneg (sub_nonneg.mpr (hφMon s x hs hsx))
      (sub_nonneg.mpr (hψMon s x hs hsx))
    exact hProduct.trans_eq (by ring)
  · have hxs : x ≤ s := sub_nonpos.mp (cut_le_zero_of_not_hasPositiveLowerBound h)
    have hProduct := mul_nonneg (sub_nonneg.mpr (hφMon x s hx hxs))
      (sub_nonneg.mpr (hψMon x s hx hxs))
    exact hProduct.trans_eq (by ring)


/-- The exact `2 gamma_phi gamma_psi` upper bound for the characteristic
of the product in PHI1's Appendix A. -/
theorem cutGrowthCharacteristic_mul_le (em : ∀ P : Prop, P ∨ ¬ P)
    {φ ψ : C → C} {s : C} (hs : 0 ≤ s) (hφZero : φ 0 = 0) (hψZero : ψ 0 = 0)
    (hφ : ∀ x, 0 ≤ x → 0 ≤ φ x) (hψ : ∀ x, 0 ≤ x → 0 ≤ ψ x)
    (hφMon : ∀ x y, 0 ≤ x → x ≤ y → φ x ≤ φ y)
    (hψMon : ∀ x y, 0 ≤ x → x ≤ y → ψ x ≤ ψ y)
    (hφs : HasPositiveLowerBound (φ s)) (hψs : HasPositiveLowerBound (ψ s))
    (hφGrowth : HasFiniteCutStepGrowth φ s) (hψGrowth : HasFiniteCutStepGrowth ψ s) :
    let G := cutGrowthCharacteristic em φ s hφ hφs hφGrowth
    let H := cutGrowthCharacteristic em ψ s hψ hψs hψGrowth
    cutGrowthCharacteristic em (fun x => φ x * ψ x) s
      (fun x hx => mul_nonneg (hφ x hx) (hψ x hx))
      (hasPositiveLowerBound_mul hφs hψs)
      (hφGrowth.mul_of_em em hs hφ hψ hφMon hψMon hψGrowth) ≤ G * H + G * H := by
  let G := cutGrowthCharacteristic em φ s hφ hφs hφGrowth
  let H := cutGrowthCharacteristic em ψ s hψ hψs hψGrowth
  have hG : 0 ≤ G := characteristic_one_pos.nonneg.trans
    (cutGrowthCharacteristic_ge_one em hφZero hφ hφs hφGrowth)
  have hH : 0 ≤ H := characteristic_one_pos.nonneg.trans
    (cutGrowthCharacteristic_ge_one em hψZero hψ hψs hψGrowth)
  apply cutGrowthCharacteristic_le
  intro x hx
  have hxs := BracketedReal.add_nonneg hx hs
  have h₁ := cutGrowthCharacteristic_step em hφ hφs hφGrowth x hx
  have h₂ := cutGrowthCharacteristic_step em hψ hψs hψGrowth x hx
  have hProduct := mul_le_mul_of_nonnegative (hφ _ hxs) (hψ _ hxs) h₁ h₂
  have hCross := characteristic_cross_le_diagonal em hφMon hψMon hx hs
  calc
    _ ≤ (G * (φ x + φ s)) * (H * (ψ x + ψ s)) := hProduct
    _ = (G * H) * ((φ x * ψ x + φ s * ψ s) + (φ x * ψ s + φ s * ψ x)) := by ring
    _ ≤ (G * H) * ((φ x * ψ x + φ s * ψ s) + (φ x * ψ x + φ s * ψ s)) :=
      cut_mul_le_mul_left (BracketedReal.add_le_add le_rfl hCross) (mul_nonneg hG hH)
    _ = _ := by ring

end PhiMeans.ChoiceFree
