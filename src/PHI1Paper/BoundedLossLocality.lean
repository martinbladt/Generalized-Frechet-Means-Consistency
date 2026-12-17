module

public import PHI1Paper.TwoPointDistanceCharacterization

@[expose] public section

/-! # A bounded metric space uses only the loss below its diameter -/
namespace PhiMeans.ChoiceFree.PHI1
open Set BracketedReal
set_option autoImplicit false
local notation "C" => CutReal
variable {X : Type*} [MeasurableSpace X]

theorem radialObjective_eq_of_loss_eq_on_distance_range
    (μ : CutMeasure X) (d : DistanceData C X) (D : C)
    (hD : ∀ x y : X, d.dist x y ≤ D)
    (φ θ : C → C) (hEq : ∀ t : C, 0 ≤ t → t ≤ D → φ t=θ t) (x : X) :
    PhiMeans.ChoiceFree.ExtendedCutIntegral.radialObjective μ d φ x=
      PhiMeans.ChoiceFree.ExtendedCutIntegral.radialObjective μ d θ x := by
  have hFun : (fun y => φ (d.dist x y))=(fun y => θ (d.dist x y)) := by
    funext y
    exact hEq _ (d.nonnegative x y) (hD x y)
  exact congrArg (PhiMeans.ChoiceFree.ExtendedCutIntegral.lowerIntegral μ) hFun

/-- Equality includes the extended-valued objectives; no finiteness or
integrability premise is needed for the loss locality claim. -/
theorem radialMinimizers_eq_of_loss_eq_on_distance_range
    (μ : CutMeasure X) (d : DistanceData C X) (D : C)
    (hD : ∀ x y : X, d.dist x y ≤ D)
    (φ θ : C → C) (hEq : ∀ t : C, 0 ≤ t → t ≤ D → φ t=θ t) :
    PhiMeans.ChoiceFree.ExtendedCutIntegral.radialMinimizers μ d φ=
      PhiMeans.ChoiceFree.ExtendedCutIntegral.radialMinimizers μ d θ := by
  have hF : PhiMeans.ChoiceFree.ExtendedCutIntegral.radialObjective μ d φ=
      PhiMeans.ChoiceFree.ExtendedCutIntegral.radialObjective μ d θ := by
    funext x
    exact radialObjective_eq_of_loss_eq_on_distance_range μ d D hD φ θ hEq x
  unfold PhiMeans.ChoiceFree.ExtendedCutIntegral.radialMinimizers
  rw [hF]

end PhiMeans.ChoiceFree.PHI1
