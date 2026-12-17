module

public import PHI1Paper.Native.ChoiceFreeCutMeasurableScalarOperations
public import PHI1ACFree.Native.ChoiceFreeCutTopology
public import PHI1Paper.Native.ChoiceFreeCutConvexBalance
@[expose] public section

/-! # Borel measurability of native radial loss observables

If the supplied sigma algebra contains the open sets of the cut-distance
topology, local scalar moduli imply measurable rational rays.  In particular,
nonnegative increasing convex radial losses are measurable.  The proof uses
the previously proved convex secant bound, with a radius chosen separately
at the point and accuracy being considered.
-/

namespace PhiMeans.ChoiceFree

open Set BracketedReal
set_option autoImplicit false
local notation "C" => CutReal
local notation "Q" => ConstructiveRational
local notation "q" => (ofBase : Q → C)
private local instance (priority := 2000) : IsOrderedRing Q :=
  BracketedReal.orderedRingOfStrictLinearOrder
private local instance (priority := 2000) : NoMaxOrder Q :=
  ⟨fun a => ⟨a + 1, lt_add_of_pos_right a ConstructiveRational.zero_lt_fraction_one⟩⟩
private local instance (priority := 2000) : AddLeftReflectLE Q where
  le_of_add_le_add_left h := IsOrderedCancelAddMonoid.le_of_add_le_add_left _ _ _ h
private local instance (priority := 2000) : AddRightReflectLE Q where
  le_of_add_le_add_right h := IsOrderedCancelAddMonoid.le_of_add_le_add_right _ _ _ h
private local instance : IsOrderedRing C := FiniteMeasurablePartition.cutOrderedRing

variable {X : Type*} [MeasurableSpace X]

/-- A local lower-continuity modulus gives Borel rational lower rays. -/
theorem measurableCutLowerRays_of_localModulus
    (d : DistanceData C X)
    (hBorel : ∀ U : Set X, @IsOpen X (cutDistanceTopology d) U → MeasurableSet U)
    {f : X → C}
    (hf : ∀ x : X, ∀ η : Q, 0 < η → ∃ r : Q, 0 < r ∧
      ∀ y : X, d.dist x y ≤ q r → f x ≤ f y + q η) :
    HasMeasurableCutLowerRays f := by
  intro a
  apply hBorel
  intro x hx
  obtain ⟨b, hab, hb⟩ := (f x).rounded hx
  have hη : (0 : Q) < b-a := sub_pos.mpr hab
  obtain ⟨r, hr, hR⟩ := hf x (b-a) hη
  refine ⟨r, hr, fun y hy => ?_⟩
  obtain ⟨u, v, hu, hv, huv⟩ := add_lower.mp (hR y hy b hb)
  have hv' : v < b-a := hv
  have hau : a < u := by
    by_cases h : a < u
    · exact h
    · have hua : u ≤ a := le_of_not_gt h
      have hbad : u+v < b := calc
        _ ≤ a+v := _root_.add_le_add hua le_rfl
        _ < a+(b-a) := _root_.add_lt_add_of_le_of_lt le_rfl hv'
        _ = b := by ring
      exact (lt_irrefl b (huv.trans hbad)).elim
  exact (f y).downward hau.le hu

private theorem distance_to_anchor_contracts (d : DistanceData C X) (z x y : X) :
    cutDistanceData.dist (d.dist z x) (d.dist z y) ≤ d.dist x y := by
  apply (cutDistanceData_dist_le_iff (d.nonnegative x y)).mpr
  constructor
  · exact (d.triangle z y x).trans
      (BracketedReal.add_le_add le_rfl ((d.symmetric y x).trans_le le_rfl))
  · exact d.triangle z x y

/-- Scalar local moduli on the nonnegative axis transfer to radial
observables on any supplied Borel cut-distance space. -/
theorem measurableCutLowerRays_radial_of_localModulus
    (d : DistanceData C X)
    (hBorel : ∀ U : Set X, @IsOpen X (cutDistanceTopology d) U → MeasurableSet U)
    (z : X) {φ : C → C}
    (hφ : ∀ s : C, 0 ≤ s → ∀ η : Q, 0 < η → ∃ r : Q, 0 < r ∧
      ∀ t : C, 0 ≤ t → cutDistanceData.dist s t ≤ q r → φ s ≤ φ t + q η) :
    HasMeasurableCutLowerRays (fun x => φ (d.dist z x)) := by
  apply measurableCutLowerRays_of_localModulus d hBorel
  intro x η hη
  obtain ⟨r, hr, hR⟩ := hφ (d.dist z x) (d.nonnegative z x) η hη
  exact ⟨r, hr, fun y hy => hR (d.dist z y) (d.nonnegative z y)
    ((distance_to_anchor_contracts d z x y).trans hy)⟩

/-- Convexity, monotonicity and nonnegativity provide the local scalar
modulus needed by the measurability theorem. -/
theorem cutConvexLoss_hasLocalScalarModulus {φ : C → C}
    (hconv : HasNonnegativeCutChordConvexity φ)
    (hnonneg : ∀ t, 0 ≤ t → 0 ≤ φ t)
    (hmono : ∀ s t, 0 ≤ s → s ≤ t → φ s ≤ φ t) :
    ∀ s : C, 0 ≤ s → ∀ η : Q, 0 < η → ∃ r : Q, 0 < r ∧
      ∀ t : C, 0 ≤ t → cutDistanceData.dist s t ≤ q r → φ s ≤ φ t + q η := by
  intro s hs η hη
  have hOneQ : (0 : Q) < 1 := by decide
  have hOne : (0 : C) ≤ 1 := ofBase_le_iff.mpr hOneQ.le
  let a := s+1
  let L := φ (a+1)
  have hsa : s ≤ a := le_add_of_nonneg_right hOne
  have hL : 0 ≤ L := hnonneg _ (BracketedReal.add_nonneg (hs.trans hsa) hOne)
  obtain ⟨δ, hδ, hSmall⟩ := UniformSimpleApproximation.exists_scalar_mul_tolerance L hη
  refine ⟨min δ 1, lt_min hδ hOneQ, fun t ht hst => ?_⟩
  have hst₁ : cutDistanceData.dist s t ≤ 1 :=
    hst.trans (ofBase_le_iff.mpr (min_le_right δ 1))
  have hta : t ≤ a := ((cutDistanceData_dist_le_iff hOne).mp hst₁).2
  have hstδ : cutDistanceData.dist s t ≤ q δ :=
    hst.trans (ofBase_le_iff.mpr (min_le_left δ 1))
  have hLoss : cutDistanceData.dist (φ s) (φ t) ≤ q η :=
    (cutAbs_loss_sub_le_of_convex_domination hconv hnonneg hmono hmono
      (fun _ _ => le_rfl) ht hs hta hsa).trans
      ((mul_le_mul_of_nonneg_left hstδ hL).trans
        ((mul_le_mul_of_nonneg_right (le_cutAbs L) (ofBase_le_iff.mpr hδ.le)).trans hSmall))
  exact ((cutDistanceData_dist_le_iff (ofBase_le_iff.mpr hη.le)).mp hLoss).1

/-- The native admissible radial loss observables satisfy the scalar
measurability input of the represented signed strong law. -/
theorem measurableCutLowerRays_radial_convexLoss
    (d : DistanceData C X)
    (hBorel : ∀ U : Set X, @IsOpen X (cutDistanceTopology d) U → MeasurableSet U)
    (z : X) {φ : C → C}
    (hconv : HasNonnegativeCutChordConvexity φ)
    (hnonneg : ∀ t, 0 ≤ t → 0 ≤ φ t)
    (hmono : ∀ s t, 0 ≤ s → s ≤ t → φ s ≤ φ t) :
    HasMeasurableCutLowerRays (fun x => φ (d.dist z x)) :=
  measurableCutLowerRays_radial_of_localModulus d hBorel z
    (cutConvexLoss_hasLocalScalarModulus hconv hnonneg hmono)

end PhiMeans.ChoiceFree
