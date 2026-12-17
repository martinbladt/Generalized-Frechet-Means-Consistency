module
public import PHI1Paper.ProjectiveDistance
public import PHI1Paper.PositiveExchange

@[expose] public noncomputable section
namespace PHI1Paper.ProjectiveExchange
open CutLocus47.ProjectiveNoChoice
open Ambient Scalar Reciprocal Symmetry
set_option linter.unusedSectionVars false
set_option linter.overlappingInstances false
set_option maxHeartbeats 2600000
set_option maxRecDepth 9000

open PhiMeans.ChoiceFree PhiMeans.ChoiceFree.PHI1 PhiMeans.ChoiceFree.PHI1.Hausdorff
open RealModel
local notation "C" => CutReal
variable (em : ∀ p : Prop, p ∨ ¬ p)

include em in
theorem consequence {X : Type} (d : DistanceData C X)
    (h : ∀ b c, ∃ T : X ≃ X, (∀ v w, d.dist (T v) (T w)=d.dist v w) ∧
      T b=c ∧ T c=b) (k : ℕ) (u : C) (x : X) : CenterConclusion d x k u := by
  apply Mass.center em
  intro y _
  obtain ⟨T,g,b,c⟩ := h x y
  exact ⟨⟨T,g,b,c⟩⟩

/-- All three projective families with their intrinsic distances.
The dimensions and normalization factors refer to the Hausdorff laws.
There is no compactness, symmetry or geodesic premise. -/
theorem projective_means (n : ℕ) (u v w : C) :
    letI := order em
    letI := strict em
    letI := supSet em
    letI := complete em
    letI := left_strict (R := C)
    letI := right_strict (R := C)
    letI := weak_order (R := C)
    letI := inverse RealModel.split
    letI := intervalSpace C
    letI := interval_basis C
    letI := finEnumeration (n+1)
    letI : StarRing C := starRingOfComm
    letI : TrivialStar C := ⟨fun _ => rfl⟩
    letI := complexSpace (R := C)
    letI := quaternionSpace (R := C)
    (∀ x : Space C C (Fin (n+1)), CenterConclusion (metric (realParts (R := C))) x n u) ∧
    (∀ x : Space C (CPlane C) (Fin (n+1)), CenterConclusion (metric (complexParts (R := C))) x (2*n) v) ∧
    (∀ x : Space C (Quaternion C) (Fin (n+1)), CenterConclusion (metric (quaternionParts (R := C))) x (4*n) w) := by
  letI := order em
  letI := strict em
  letI := supSet em
  letI := complete em
  letI := left_strict (R := C)
  letI := right_strict (R := C)
  letI := weak_order (R := C)
  letI := inverse RealModel.split
  letI := intervalSpace C
  letI := interval_basis C
  letI := finEnumeration (n+1)
  letI : StarRing C := starRingOfComm
  letI : TrivialStar C := ⟨fun _ => rfl⟩
  letI := complexSpace (R := C)
  letI := quaternionSpace (R := C)
  obtain ⟨_,a,b,c⟩ := RealModel.symmetric_spaces em n
  exact ⟨consequence em _ (swaps _ a) _ _,consequence em _ (swaps _ b) _ _,
    consequence em _ (swaps _ c) _ _⟩

end PHI1Paper.ProjectiveExchange
