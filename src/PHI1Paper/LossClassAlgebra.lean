module

public import PHI1Paper.Population

@[expose] public section

/-! # Closure of the actual admissible finite-growth loss class -/
namespace PhiMeans.ChoiceFree.PHI1
open Set BracketedReal
set_option autoImplicit false
local notation "C" => CutReal
local notation "Q" => ConstructiveRational
private local instance : IsOrderedRing C := FiniteMeasurablePartition.cutOrderedRing
private local instance (priority := 2000) : IsOrderedRing Q :=
  BracketedReal.orderedRingOfStrictLinearOrder
private local instance (priority := 2000) : NoMaxOrder Q :=
  ⟨fun a => ⟨a+1,lt_add_of_pos_right a ConstructiveRational.zero_lt_fraction_one⟩⟩

theorem AdmissibleLoss.smul {φ : C → C} (hφ : AdmissibleLoss φ)
    {c : C} (hc : HasPositiveLowerBound c) : AdmissibleLoss (fun x => c*φ x) where
  convex := hφ.convex.smul hc.nonneg
  zero := by rw [hφ.zero,mul_zero]
  nonnegative := fun x hx => mul_nonneg hc.nonneg (hφ.nonnegative x hx)
  strictlyIncreasing := by
    intro a b ha hab
    have H := hasPositiveLowerBound_mul hc (hφ.strictlyIncreasing a b ha hab)
    exact (show c*(φ b-φ a) = c*φ b-c*φ a by ring) ▸ H

theorem AdmissibleLoss.add {φ ψ : C → C} (hφ : AdmissibleLoss φ)
    (hψ : AdmissibleLoss ψ) : AdmissibleLoss (fun x => φ x+ψ x) where
  convex := hφ.convex.add hψ.convex
  zero := by rw [hφ.zero,hψ.zero,_root_.add_zero]
  nonnegative := fun x hx => _root_.add_nonneg (hφ.nonnegative x hx) (hψ.nonnegative x hx)
  strictlyIncreasing := by
    intro a b ha hab
    have h₁ := hφ.strictlyIncreasing a b ha hab
    have h₂ := hψ.strictlyIncreasing a b ha hab
    have H := h₁.mono (le_add_of_nonneg_right h₂.nonneg)
    exact (show (φ b-φ a)+(ψ b-ψ a) = (φ b+ψ b)-(φ a+ψ a) by ring) ▸ H

theorem AdmissibleLoss.mul (em : ∀ P : Prop, P ∨ ¬ P) {φ ψ : C → C}
    (hφ : AdmissibleLoss φ) (hψ : AdmissibleLoss ψ) :
    AdmissibleLoss (fun x => φ x*ψ x) where
  convex := HasNonnegativeCutChordConvexity.mul_of_em em hφ.convex hψ.convex
    hφ.nonnegative hψ.nonnegative (hφ.monotone em) (hψ.monotone em)
  zero := by rw [hφ.zero,hψ.zero,mul_zero]
  nonnegative := fun x hx => mul_nonneg (hφ.nonnegative x hx) (hψ.nonnegative x hx)
  strictlyIncreasing := by
    intro a b ha hab
    have hb : HasPositiveLowerBound b := hab.mono (sub_le_self b ha)
    have hψb : HasPositiveLowerBound (ψ b) := by
      have H := hψ.strictlyIncreasing 0 b le_rfl (by simpa only [sub_zero] using hb)
      simpa only [hψ.zero,sub_zero] using H
    have h₁ := hφ.strictlyIncreasing a b ha hab
    have h₂ := hψ.strictlyIncreasing a b ha hab
    have H := (hasPositiveLowerBound_mul hψb h₁).mono
      (le_add_of_nonneg_right (mul_nonneg (hφ.nonnegative a ha) h₂.nonneg))
    exact (show ψ b*(φ b-φ a)+φ a*(ψ b-ψ a) = φ b*ψ b-φ a*ψ a by ring) ▸ H

theorem FiniteGrowthLoss.smul {φ : C → C} (hφ : FiniteGrowthLoss φ)
    {c : C} (hc : HasPositiveLowerBound c) : FiniteGrowthLoss (fun x => c*φ x) :=
  ⟨hφ.admissible.smul hc,hφ.growth.smul hc.nonneg⟩

theorem FiniteGrowthLoss.add {φ ψ : C → C} (hφ : FiniteGrowthLoss φ)
    (hψ : FiniteGrowthLoss ψ) : FiniteGrowthLoss (fun x => φ x+ψ x) :=
  ⟨hφ.admissible.add hψ.admissible,
    hφ.growth.add (ofBase_le_iff.mpr ConstructiveRational.zero_lt_fraction_one.le)
      hφ.admissible.nonnegative hψ.admissible.nonnegative hψ.growth⟩

theorem FiniteGrowthLoss.mul (em : ∀ P : Prop, P ∨ ¬ P) {φ ψ : C → C}
    (hφ : FiniteGrowthLoss φ) (hψ : FiniteGrowthLoss ψ) :
    FiniteGrowthLoss (fun x => φ x*ψ x) :=
  ⟨hφ.admissible.mul em hψ.admissible,
    hφ.growth.mul_of_em em (ofBase_le_iff.mpr ConstructiveRational.zero_lt_fraction_one.le)
      hφ.admissible.nonnegative hψ.admissible.nonnegative
      (hφ.admissible.monotone em) (hψ.admissible.monotone em) hψ.growth⟩

theorem growthCharacteristic_smul (em : ∀ P : Prop, P ∨ ¬ P) {φ : C → C}
    (hφ : FiniteGrowthLoss φ) {c : C} (hc : HasPositiveLowerBound c) :
    growthCharacteristic em (fun x => c*φ x) (hφ.smul hc) = growthCharacteristic em φ hφ :=
  cutGrowthCharacteristic_smul em hc hφ.admissible.nonnegative
    hφ.admissible.positiveAtOne hφ.growth

theorem growthCharacteristic_add_le (em : ∀ P : Prop, P ∨ ¬ P) {φ ψ : C → C}
    (hφ : FiniteGrowthLoss φ) (hψ : FiniteGrowthLoss ψ) :
    growthCharacteristic em (fun x => φ x+ψ x) (hφ.add hψ) ≤
      growthCharacteristic em φ hφ ⊔ growthCharacteristic em ψ hψ :=
  cutGrowthCharacteristic_add_le em (ofBase_le_iff.mpr ConstructiveRational.zero_lt_fraction_one.le)
    hφ.admissible.nonnegative hψ.admissible.nonnegative
    hφ.admissible.positiveAtOne hψ.admissible.positiveAtOne hφ.growth hψ.growth

theorem growthCharacteristic_mul_le (em : ∀ P : Prop, P ∨ ¬ P) {φ ψ : C → C}
    (hφ : FiniteGrowthLoss φ) (hψ : FiniteGrowthLoss ψ) :
    growthCharacteristic em (fun x => φ x*ψ x) (hφ.mul em hψ) ≤
      2*growthCharacteristic em φ hφ*growthCharacteristic em ψ hψ := by
  have H := cutGrowthCharacteristic_mul_le em (s := (1 : C))
    (ofBase_le_iff.mpr ConstructiveRational.zero_lt_fraction_one.le)
    hφ.admissible.zero hψ.admissible.zero hφ.admissible.nonnegative hψ.admissible.nonnegative
    (hφ.admissible.monotone em) (hψ.admissible.monotone em)
    hφ.admissible.positiveAtOne hψ.admissible.positiveAtOne hφ.growth hψ.growth
  exact H.trans_eq (by dsimp only [growthCharacteristic]; ring)

end PhiMeans.ChoiceFree.PHI1
