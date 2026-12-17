module
public import CutLocus47.ProjectiveMaps
public import CutLocus47.ProjectiveReal
@[expose] public noncomputable section

namespace CutLocus47.ProjectiveNoChoice.RealModel

open PhiMeans.ChoiceFree Ambient Scalar
local notation "C" => CutReal
variable (em : ∀ p : Prop, p ∨ ¬ p)

/-- The complete projective theorem for the Lee / PHI1 cut reals.
No scalar operations, order instances, suprema or geometric data are arguments.
The logic parameter is a proposition and does not provide Decidable. -/
theorem projective_spaces (n : ℕ) :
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
    Geometry (realParts (R := C)) (Fin (n+1)) ∧
    Geometry (complexParts (R := C)) (Fin (n+1)) ∧
    Geometry (quaternionParts (R := C)) (Fin (n+1)) := by
  let := order em
  let := strict em
  let := supSet em
  let := complete em
  exact Ambient.projective_spaces RealModel.split n

/-- The projective equations and the geodesic symmetry for all three families. -/
theorem symmetric_spaces (n : ℕ) :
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
    (Geometry (realParts (R := C)) (Fin (n+1)) ∧
    Geometry (complexParts (R := C)) (Fin (n+1)) ∧
    Geometry (quaternionParts (R := C)) (Fin (n+1))) ∧
    Symmetry.Laws (realParts (R := C)) (Fin (n+1)) ∧
    Symmetry.Laws (complexParts (R := C)) (Fin (n+1)) ∧
    Symmetry.Laws (quaternionParts (R := C)) (Fin (n+1)) := by
  let := order em
  let := strict em
  let := supSet em
  let := complete em
  let := left_strict (R := C)
  let := right_strict (R := C)
  let := weak_order (R := C)
  let := inverse RealModel.split
  exact ⟨projective_spaces em n,Symmetry.real_projective C n,
    Symmetry.complex_projective C n,Symmetry.quaternionic_projective C n⟩

/-- Matrix maps and both explicit equivalences for all three coefficient algebras. -/
theorem projective_maps (n : ℕ) :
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
    Maps.Laws (realParts (R := C)) (Fin (n+1)) ∧
    Maps.Laws (complexParts (R := C)) (Fin (n+1)) ∧
    Maps.Laws (quaternionParts (R := C)) (Fin (n+1)) := by
  let := order em
  let := strict em
  let := supSet em
  let := complete em
  let := left_strict (R := C)
  let := right_strict (R := C)
  let := weak_order (R := C)
  let := inverse RealModel.split
  exact ⟨Maps.real_projective C n,Maps.complex_projective C n,
    Maps.quaternionic_projective C n⟩

end CutLocus47.ProjectiveNoChoice.RealModel
