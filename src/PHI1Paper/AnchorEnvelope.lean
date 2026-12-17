module

public import PHI1Paper.CenteredAnchor

@[expose] public section

/-! # The factor-one anchor-envelope inequality

Convex increments increase with their starting point. This proves the
exact envelope transport bound stated in PHI1, strengthening the factor-two
bound sufficient for continuation09. No growth or ordinary moment is used.
-/
namespace PhiMeans.ChoiceFree.PHI1
open Set BracketedReal ExtendedCutIntegral PHI1ACFree.CompactAnalysis
set_option autoImplicit false
universe u
local notation "C" => CutReal
local notation "Q" => ConstructiveRational
private local instance (priority := 2000) : IsOrderedRing Q :=
  BracketedReal.orderedRingOfStrictLinearOrder
private local instance (priority := 2000) : AddLeftReflectLE Q where
  le_of_add_le_add_left h := IsOrderedCancelAddMonoid.le_of_add_le_add_left _ _ _ h
private local instance (priority := 2000) : AddRightReflectLE Q where
  le_of_add_le_add_right h := IsOrderedCancelAddMonoid.le_of_add_le_add_right _ _ _ h
private local instance : IsOrderedRing C := FiniteMeasurablePartition.cutOrderedRing

/-- Convex increments of a fixed nonnegative length are monotone in
their starting point, including zero length. -/
theorem convex_increment_monotone_start (em : ∀ P : Prop, P ∨ ¬ P)
    {φ : C → C} (hConvex : HasNonnegativeCutChordConvexity φ)
    {a b R : C} (ha : 0 ≤ a) (hab : a ≤ b) (hR : 0 ≤ R) :
    φ (a+R)-φ a ≤ φ (b+R)-φ b := by
  rcases em (HasPositiveLowerBound R) with hPos | hZero
  · have hAR : HasPositiveLowerBound ((a+R)-a) := by
      rw [show (a+R)-a = R by ring]
      exact hPos
    have hBR : HasPositiveLowerBound ((b+R)-b) := by
      rw [show (b+R)-b = R by ring]
      exact hPos
    have hAB : HasPositiveLowerBound ((b+R)-a) := hPos.mono (by
      calc
        R = (a+R)-a := by ring
        _ ≤ (b+R)-a := sub_le_sub_right (BracketedReal.add_le_add hab le_rfl) a)
    have hSecants := hConvex.hasMonotoneCutSecants
    have hSlope := (hSecants.right a (a+R) (b+R) ha
      (BracketedReal.add_le_add hab le_rfl) hAR hAB).trans
      (hSecants.left a b (b+R) ha hab hAB hBR)
    have hAMul : cutSecantSlope φ a (a+R) hAR*R = φ (a+R)-φ a := by
      simpa only [show (a+R)-a = R by ring] using cutSecantSlope_mul φ hAR
    have hBMul : cutSecantSlope φ b (b+R) hBR*R = φ (b+R)-φ b := by
      simpa only [show (b+R)-b = R by ring] using cutSecantSlope_mul φ hBR
    exact hAMul.symm.trans_le ((cut_mul_le_mul_right hSlope hR).trans_eq hBMul)
  · have hEq : R = 0 := BracketedReal.le_antisymm
      (cut_le_zero_of_not_hasPositiveLowerBound hZero) hR
    rw [hEq,_root_.add_zero,_root_.add_zero,sub_self,sub_self]

/-- The actual family envelope is monotone in its nonnegative base point. -/
theorem centeredEnvelope_monotone_start (em : ∀ P : Prop, P ∨ ¬ P)
    (Ψ : Set (C → C)) (hne : Ψ.Nonempty) (hΨ : ∀ φ ∈ Ψ, AdmissibleLoss φ)
    (hCompact : HasLossOpenSubcovers.{u} Ψ) (R a b : C)
    (hR : 0 ≤ R) (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a ≤ b) :
    centeredEnvelope em Ψ hne hΨ hCompact R a hR ha ≤
      centeredEnvelope em Ψ hne hΨ hCompact R b hR hb := by
  apply (centeredEnvelope_spec em Ψ hne hΨ hCompact R a hR ha).2
  intro φ hφ
  exact (convex_increment_monotone_start em (hΨ φ hφ).convex ha hab hR).trans
    ((centeredEnvelope_spec em Ψ hne hΨ hCompact R b hR hb).1 φ hφ)

/-- Enlarging the increment radius increases the actual envelope. -/
theorem centeredEnvelope_monotone_radius (em : ∀ P : Prop, P ∨ ¬ P)
    (Ψ : Set (C → C)) (hne : Ψ.Nonempty) (hΨ : ∀ φ ∈ Ψ, AdmissibleLoss φ)
    (hCompact : HasLossOpenSubcovers.{u} Ψ) (R S r : C)
    (hR : 0 ≤ R) (hS : 0 ≤ S) (hr : 0 ≤ r) (hRS : R ≤ S) :
    centeredEnvelope em Ψ hne hΨ hCompact R r hR hr ≤
      centeredEnvelope em Ψ hne hΨ hCompact S r hS hr := by
  apply (centeredEnvelope_spec em Ψ hne hΨ hCompact R r hR hr).2
  intro φ hφ
  exact (sub_le_sub_right ((hΨ φ hφ).monotone em _ _
    (_root_.add_nonneg hr hR) (BracketedReal.add_le_add le_rfl hRS)) _).trans
      ((centeredEnvelope_spec em Ψ hne hΨ hCompact S r hS hr).1 φ hφ)

variable {X : Type u}

/-- Exact factor-one anchor inequality from the manuscript. -/
theorem centeredEnvelope_changeAnchor_le_one
    (em : ∀ P : Prop, P ∨ ¬ P) (d : DistanceData C X)
    (Ψ : Set (C → C)) (hne : Ψ.Nonempty) (hΨ : ∀ φ ∈ Ψ, AdmissibleLoss φ)
    (hCompact : HasLossOpenSubcovers.{u} Ψ) (z w y : X)
    (R : C) (hR : 0 ≤ R) :
    centeredEnvelope em Ψ hne hΨ hCompact R (d.dist w y) hR (d.nonnegative w y) ≤
      centeredEnvelope em Ψ hne hΨ hCompact (d.dist z w+R) (d.dist z y)
        (_root_.add_nonneg (d.nonnegative z w) hR) (d.nonnegative z y) := by
  apply (centeredEnvelope_spec em Ψ hne hΨ hCompact R (d.dist w y) hR (d.nonnegative w y)).2
  intro φ hφ
  have hStart : d.dist w y ≤ d.dist z y+d.dist z w := by
    exact (d.triangle w z y).trans_eq (by rw [d.symmetric w z]; abel)
  have hInc := convex_increment_monotone_start em (hΨ φ hφ).convex
    (d.nonnegative w y) hStart hR
  have hMon := (hΨ φ hφ).monotone em _ _ (d.nonnegative z y)
    (le_add_of_nonneg_right (d.nonnegative z w))
  calc
    φ (d.dist w y+R)-φ (d.dist w y) ≤
      φ ((d.dist z y+d.dist z w)+R)-φ (d.dist z y+d.dist z w) := hInc
    _ ≤ φ ((d.dist z y+d.dist z w)+R)-φ (d.dist z y) := sub_le_sub_left hMon _
    _ = φ (d.dist z y+(d.dist z w+R))-φ (d.dist z y) := by rw [_root_.add_assoc]
    _ ≤ _ := (centeredEnvelope_spec em Ψ hne hΨ hCompact (d.dist z w+R) (d.dist z y)
      (_root_.add_nonneg (d.nonnegative z w) hR) (d.nonnegative z y)).1 φ hφ

variable [MeasurableSpace X]

/-- Anchor transport of the full centered moment follows from one
pointwise majorant; it does not need an additional measurability premise. -/
theorem centeredMoment_changeAnchor_of_envelope
    (em : ∀ P : Prop, P ∨ ¬ P) (μ : CutMeasure X) (d : DistanceData C X)
    (Ψ : Set (C → C)) (hne : Ψ.Nonempty) (hΨ : ∀ φ ∈ Ψ, AdmissibleLoss φ)
    (hCompact : HasLossOpenSubcovers.{u} Ψ) (z w : X)
    (hMoment : HasCenteredMoment em μ d Ψ hne hΨ hCompact z) :
    HasCenteredMoment em μ d Ψ hne hΨ hCompact w := by
  intro R hR
  have hA : HasPositiveLowerBound (d.dist z w+R) :=
    hR.mono (le_add_of_nonneg_left (d.nonnegative z w))
  apply hasFiniteValue_mono μ (hMoment (d.dist z w+R) hA)
  intro y
  exact centeredEnvelope_changeAnchor_le_one em d Ψ hne hΨ hCompact z w y R hR.nonneg

theorem centeredMoment_anchor_iff
    (em : ∀ P : Prop, P ∨ ¬ P) (μ : CutMeasure X) (d : DistanceData C X)
    (Ψ : Set (C → C)) (hne : Ψ.Nonempty) (hΨ : ∀ φ ∈ Ψ, AdmissibleLoss φ)
    (hCompact : HasLossOpenSubcovers.{u} Ψ) (z w : X) :
    HasCenteredMoment em μ d Ψ hne hΨ hCompact z ↔
      HasCenteredMoment em μ d Ψ hne hΨ hCompact w :=
  ⟨centeredMoment_changeAnchor_of_envelope em μ d Ψ hne hΨ hCompact z w,
   centeredMoment_changeAnchor_of_envelope em μ d Ψ hne hΨ hCompact w z⟩

end PhiMeans.ChoiceFree.PHI1
