module

public import PHI1Paper.PositiveIntegralScaling
public import PHI1Paper.PowerLossExamples

@[expose] public section

/-! # Actual power objectives under positive metric rescaling -/
namespace PhiMeans.ChoiceFree
open Set BracketedReal ExtendedCutIntegral
set_option autoImplicit false
local notation "C" => CutReal
local notation "Q" => ConstructiveRational
local notation "q" => (ofBase : Q → C)
private local instance : IsOrderedRing C := FiniteMeasurablePartition.cutOrderedRing
private local instance (priority := 2000) : IsOrderedRing Q :=
  BracketedReal.orderedRingOfStrictLinearOrder
private local instance (priority := 2000) : NoMaxOrder Q :=
  ⟨fun a => ⟨a+1,lt_add_of_pos_right a ConstructiveRational.zero_lt_fraction_one⟩⟩
variable {X : Type*}

def scaledCutDistance (d : DistanceData C X) (a : PositiveCut) : DistanceData C X where
  dist x y := a.1*d.dist x y
  nonnegative x y := mul_nonneg a.2.nonneg (d.nonnegative x y)
  eq_zero_iff x y := by
    constructor
    · intro h
      apply (d.eq_zero_iff x y).mp
      apply BracketedReal.le_antisymm _ (d.nonnegative x y)
      apply le_of_cut_mul_le_mul_right a.2
      rw [zero_mul,_root_.mul_comm,h]
    · intro h
      rw [(d.eq_zero_iff x y).mpr h,mul_zero]
  symmetric x y := congrArg (fun t : C => a.1*t) (d.symmetric x y)
  triangle x y z := (mul_le_mul_of_nonneg_left (d.triangle x y z) a.2.nonneg).trans_eq (mul_add _ _ _)

theorem scaledCutDistance_open_iff (d : DistanceData C X) (a : PositiveCut) (U : Set X) :
    @IsOpen X (cutDistanceTopology (scaledCutDistance d a)) U ↔
      @IsOpen X (cutDistanceTopology d) U := by
  constructor
  · intro h x hx
    obtain ⟨r,hr,hBall⟩ := h x hx
    obtain ⟨s,hs,hSmall⟩ := UniformSimpleApproximation.exists_scalar_mul_tolerance a.1 hr
    refine ⟨s,hs,fun y hy => hBall y ?_⟩
    change a.1*d.dist x y ≤ q r
    exact (mul_le_mul_of_nonneg_left hy a.2.nonneg).trans
      ((mul_le_mul_of_nonneg_right (le_cutAbs a.1) (ofBase_le_iff.mpr hs.le)).trans hSmall)
  · intro h x hx
    obtain ⟨r,hr,hBall⟩ := h x hx
    let b := reciprocalPositive a.1 a.2
    have hb : 0 ≤ b := (reciprocalPositive_hasPositiveLowerBound a.2).nonneg
    obtain ⟨s,hs,hSmall⟩ := UniformSimpleApproximation.exists_scalar_mul_tolerance b hr
    refine ⟨s,hs,fun y hy => hBall y ?_⟩
    have H := mul_le_mul_of_nonneg_left hy hb
    change b*(a.1*d.dist x y) ≤ b*q s at H
    rw [positive_inverse_mul] at H
    exact H.trans ((mul_le_mul_of_nonneg_right (le_cutAbs b) (ofBase_le_iff.mpr hs.le)).trans hSmall)

theorem scaledCutDistance_borel_eq (d : DistanceData C X) (a : PositiveCut) :
    cutBorelSpace (scaledCutDistance d a) = cutBorelSpace d := by
  have hSets : {U : Set X | @IsOpen X (cutDistanceTopology (scaledCutDistance d a)) U} =
      {U : Set X | @IsOpen X (cutDistanceTopology d) U} := by
    ext U
    exact scaledCutDistance_open_iff d a U
  exact congrArg MeasurableSpace.generateFrom hSets

namespace PHI1
variable [MeasurableSpace X]

theorem power_radialObjective_metric_scale (em : ∀ P : Prop, P ∨ ¬ P)
    (μ : CutMeasure X) (d : DistanceData C X) (a : PositiveCut)
    (p : C) (hp : 1 ≤ p) (x : X) :
    radialObjective μ (scaledCutDistance d a) (cutNonnegativePower p hp) x =
      positiveScaleLower (cutPower a p) (radialObjective μ d (cutNonnegativePower p hp) x) := by
  have H := lowerIntegral_congr μ (fun y =>
    cutNonnegativePower_positive_scale em p hp a (d.nonnegative x y))
  exact H.trans (lowerIntegral_positive_mul em μ (cutPower a p)
    (fun y => (cutNonnegativePower_admissible em p hp).nonnegative _ (d.nonnegative x y)))

theorem power_finiteAt_metric_scale_iff (em : ∀ P : Prop, P ∨ ¬ P)
    (μ : CutMeasure X) (d : DistanceData C X) (a : PositiveCut)
    (p : C) (hp : 1 ≤ p) (x : X) :
    FiniteAt μ (scaledCutDistance d a) (cutNonnegativePower p hp) x ↔
      FiniteAt μ d (cutNonnegativePower p hp) x := by
  have H : (fun y => cutNonnegativePower p hp ((scaledCutDistance d a).dist x y)) =
      (fun y => (cutPower a p).1*cutNonnegativePower p hp (d.dist x y)) :=
    funext (fun y => cutNonnegativePower_positive_scale em p hp a (d.nonnegative x y))
  change HasFiniteValue μ _ ↔ HasFiniteValue μ _
  rw [H]
  exact hasFiniteValue_positive_mul μ (cutPower a p)
    (fun y => (cutNonnegativePower_admissible em p hp).nonnegative _ (d.nonnegative x y))

/-- Positive metric rescaling preserves the entire actual minimizing set,
including the case in which every objective is infinite. -/
theorem power_radialMinimizers_metric_scale (em : ∀ P : Prop, P ∨ ¬ P)
    (μ : CutMeasure X) (d : DistanceData C X) (a : PositiveCut)
    (p : C) (hp : 1 ≤ p) :
    radialMinimizers μ (scaledCutDistance d a) (cutNonnegativePower p hp) =
      radialMinimizers μ d (cutNonnegativePower p hp) := by
  have hOrder (x z : X) :
      radialObjective μ (scaledCutDistance d a) (cutNonnegativePower p hp) x ⊆
        radialObjective μ (scaledCutDistance d a) (cutNonnegativePower p hp) z ↔
      radialObjective μ d (cutNonnegativePower p hp) x ⊆
        radialObjective μ d (cutNonnegativePower p hp) z := by
    have hX : (fun y => cutNonnegativePower p hp ((scaledCutDistance d a).dist x y)) =
        (fun y => (cutPower a p).1*cutNonnegativePower p hp (d.dist x y)) :=
      funext (fun y => cutNonnegativePower_positive_scale em p hp a (d.nonnegative x y))
    have hZ : (fun y => cutNonnegativePower p hp ((scaledCutDistance d a).dist z y)) =
        (fun y => (cutPower a p).1*cutNonnegativePower p hp (d.dist z y)) :=
      funext (fun y => cutNonnegativePower_positive_scale em p hp a (d.nonnegative z y))
    unfold radialObjective
    rw [hX,hZ]
    exact lowerIntegral_positive_mul_order_iff em μ (cutPower a p)
      (fun y => (cutNonnegativePower_admissible em p hp).nonnegative _ (d.nonnegative x y))
      (fun y => (cutNonnegativePower_admissible em p hp).nonnegative _ (d.nonnegative z y))
  ext x
  exact ⟨fun h z => (hOrder x z).mp (h z),fun h z => (hOrder x z).mpr (h z)⟩

end PHI1
end PhiMeans.ChoiceFree
