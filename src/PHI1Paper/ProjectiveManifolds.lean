module
public import PHI1Paper.ProjectiveMeans
public import CutLocus47.ProjectiveManifold

@[expose] public noncomputable section
namespace PHI1Paper.ProjectiveExchange
open CutLocus47.ProjectiveNoChoice
open Ambient Scalar Reciprocal Symmetry
set_option linter.unusedSectionVars false
set_option linter.overlappingInstances false
set_option maxHeartbeats 2600000
set_option maxRecDepth 9000


open Calculus Affine Fields
attribute [local instance] finEnumeration
section
variable {R K J : Type} [CommRing R] [ScalarOrder R] [IsStrictOrderedRing R]
  [IsOrderedRing R] [AddLeftStrictMono R] [AddRightStrictMono R]
  [Reciprocal R] [SupSet R] [Scalar.Complete R] [TopologicalSpace R]
  [IntervalBasis R] [Ring K] [StarRing K] [Algebra R K] [TopologicalSpace K]
  {D : Parts R K} (B : Components D J) [Collect J] [Listing J] [DecidableEq J]

/-- The distance used in PHI1 is attained by piecewise travel and
detects the cut relation defined by the Levi-Civita connection. -/
def CutLengths (n : ℕ) : Prop :=
  ∀ p q : Space R K (Fin (n+1)),
    Travel D p.val q.val ((metric D).dist p q) ∧
    (∀ l, Travel D p.val q.val l → (metric D).dist p q ≤ l) ∧
    (CutLC B p.val q.val ↔ (metric D).dist p q = Rotation.half (Rotation.pi R))

theorem length_and_cut {n : ℕ} (a : Manifold.Laws B n) : CutLengths B n := by
  intro p q
  obtain ⟨x,hx,ex⟩ := p.property
  obtain ⟨y,hy,ey⟩ := q.property
  change Travel D p.val q.val (Ambient.dist D p.val q.val) ∧
    (∀ l, Travel D p.val q.val l → Ambient.dist D p.val q.val ≤ l) ∧
    (CutLC B p.val q.val ↔ Ambient.dist D p.val q.val = Rotation.half (Rotation.pi R))
  rw [a.cut p.val p.property,←ex,←ey]
  have h := a.lengths.piecewise x y hx hy
  exact ⟨h.1,h.2,(a.lengths.criteria x y hx hy).2.2.1⟩

end

open PhiMeans.ChoiceFree PhiMeans.ChoiceFree.PHI1 PhiMeans.ChoiceFree.PHI1.Hausdorff
open RealModel
local notation "C" => CutReal
variable (em : ∀ p : Prop, p ∨ ¬ p)

theorem smooth_projective_means (n : ℕ) (u v w : C) :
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
    (Manifold.Laws (realComponents C) n ∧ CutLengths (realComponents C) n) ∧
    (Manifold.Laws (complexComponents C) n ∧ CutLengths (complexComponents C) n) ∧
    (Manifold.Laws (quaternionComponents C) n ∧ CutLengths (quaternionComponents C) n) ∧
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

  obtain ⟨a,b,c⟩ := RealModel.projective_manifolds em n
  exact ⟨⟨a,length_and_cut _ a⟩,⟨b,length_and_cut _ b⟩,⟨c,length_and_cut _ c⟩,
    projective_means em n u v w⟩
end PHI1Paper.ProjectiveExchange
