module
public import PHI1Paper.MetricDifferential
public import PhiMeans.Geometry.ChoiceFreeCutRadialBisector28
public import PHI1Paper.NormalProperness
public import PHI1Paper.ChartDensity
@[expose] public section

namespace PhiMeans.ChoiceFree.PHI1.Hausdorff
open Set BracketedReal ExtendedCutIntegral
open PHI1ACFree.CompactAnalysis
set_option autoImplicit false
universe u
local notation "C" => CutReal
local notation "Q" => ConstructiveRational

private local instance (priority := 2500) : IsOrderedRing Q :=
  BracketedReal.orderedRingOfStrictLinearOrder
private local instance (priority := 2500) : NoMaxOrder Q :=
  ⟨fun a => ⟨a+1,lt_add_of_pos_right a ConstructiveRational.zero_lt_fraction_one⟩⟩
private local instance (priority := 2500) : AddLeftReflectLE Q where
  le_of_add_le_add_left h := IsOrderedCancelAddMonoid.le_of_add_le_add_left _ _ _ h
private local instance (priority := 2500) : AddRightReflectLE Q where
  le_of_add_le_add_right h := IsOrderedCancelAddMonoid.le_of_add_le_add_right _ _ _ h
private local instance : IsOrderedRing C := FiniteMeasurablePartition.cutOrderedRing
private local instance (priority := 2500) : AddLeftReflectLE C where
  le_of_add_le_add_left {a _ _} h := by
    have H := BracketedReal.add_le_add (le_rfl : -a ≤ -a) h
    simpa only [← _root_.add_assoc, neg_add_cancel, _root_.zero_add] using H
private local instance (priority := 2500) : AddRightReflectLE C where
  le_of_add_le_add_right {a _ _} h := by
    have H := BracketedReal.add_le_add h (le_rfl : -a ≤ -a)
    simpa only [_root_.add_assoc, add_neg_cancel, _root_.add_zero] using H

open PHI1ACFree PHI1Paper.Specialize
set_option maxHeartbeats 1300000
variable (em : ∀ P : Prop, P ∨ ¬P)
variable {X : Type} {d : DistanceData C X} {a b x y z w : X}

open CutEuclidean
variable {n : ℕ} {p : X} {f : Tangent n → X}

include em in
theorem atlas_backward_extension (a : NormalAtlas d n) (length : LengthConverse.Intrinsic d) :
    HasUniqueBackwardExtension28 d := by
  have k := proper_of_atlas em a length
  have nb := nonbranching_of_local em k (divide_chord em k length) (opposites_of_atlas em a)
  rintro p z x y ⟨r,pr,l⟩
  exact nb p z x y ((positive_gap pr).trans_le (ofBase_le_of_lower l))

include em in
theorem bisector_single_intersection (a : NormalAtlas d n) (length : LengthConverse.Intrinsic d)
    {q : X} (ne : p≠q) (hx : x∈bisector d p q) (hy : y∈bisector d p q)
    (seg : Between d p x y) : x=y := by
  rcases em (x=y) with h|h
  · exact h
  exact (radialBisector_unique28 d (atlas_backward_extension em a length) ne
    hx hy seg (CutScalars.positive_lower_of_pos em (positive_distance d h))).elim

end PhiMeans.ChoiceFree.PHI1.Hausdorff
