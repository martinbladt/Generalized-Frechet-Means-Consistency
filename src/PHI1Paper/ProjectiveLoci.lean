module
public import PHI1Paper.ProjectiveManifolds
public import CutLocus47.ProjectiveVariation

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


/-- For complex and quaternionic projectors the first conjugate locus
is the farthest distance sphere in the PHI1 metric. -/
def PhaseSphere (n : ℕ) :=
  ∀ p q : Space R K (Fin (n+1)),
    q.val ∈ Jacobi.firstLocus B p.val ↔ (metric D).dist p q = Rotation.half (Rotation.pi R)

theorem phase_sphere {n : ℕ} {V : Type} [Add V] [SMul R V] (h : CutLengths B n)
    (k : Jacobi.PhaseIndex B n V) : PhaseSphere B n := by
  intro p q
  obtain ⟨x,hx,ex⟩ := p.property
  have eq := k.locus x hx
  change put (P x)=p.val at ex
  rw [ex] at eq
  rw [eq]
  exact (h p q).2.2

variable [StarRing R] [TrivialStar R]

/-- A real first conjugate endpoint exists precisely at distance zero
when the projective dimension is at least two. -/
def RealDiagonal (R : Type) [CommRing R] [ScalarOrder R] [IsStrictOrderedRing R]
    [IsOrderedRing R] [AddLeftStrictMono R] [AddRightStrictMono R] [Reciprocal R]
    [SupSet R] [Scalar.Complete R] [TopologicalSpace R] [IntervalBasis R]
    [StarRing R] [TrivialStar R] (n : ℕ) :=
  ∀ p q : Space R R (Fin (n+1)),
    q.val ∈ Jacobi.firstLocus (realComponents R) p.val ↔
      2≤n ∧ (metric (realParts (R:=R))).dist p q=0

theorem real_diagonal {n : ℕ} (h : Jacobi.RealIndex R n) : RealDiagonal R n := by
  intro p q
  obtain ⟨x,hx,ex⟩ := p.property
  have e := h.locus x hx
  change put (P x)=p.val at ex
  rw [ex] at e
  rw [e,(metric (realParts (R:=R))).eq_zero_iff]
  exact and_congr_right (fun _ =>
    ⟨fun f => Subtype.ext (Eq.symm f),fun f => congrArg (fun z : Space R R (Fin (n+1)) => z.val) f.symm⟩)

end

open PhiMeans.ChoiceFree PhiMeans.ChoiceFree.PHI1 PhiMeans.ChoiceFree.PHI1.Hausdorff
open RealModel
local notation "C" => CutReal
variable (em : ∀ p : Prop, p ∨ ¬ p)

theorem projective_metric_loci (n : ℕ) (u v w : C) :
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
    (Jacobi.Laws (realComponents C) n ∧ RealDiagonal C n) ∧
    (Jacobi.Laws (complexComponents C) n ∧ PhaseSphere (complexComponents C) n) ∧
    (Jacobi.Laws (quaternionComponents C) n ∧ PhaseSphere (quaternionComponents C) n) ∧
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


  obtain ⟨_,⟨_,k⟩,⟨_,h⟩,centres⟩ := smooth_projective_means em n u v w
  obtain ⟨⟨a,ha⟩,⟨b,hb⟩,⟨c,hc⟩⟩ := RealModel.projective_conjugacy em n
  exact ⟨⟨a,real_diagonal ha⟩,⟨b,phase_sphere _ k hb⟩,⟨c,phase_sphere _ h hc⟩,centres⟩

end PHI1Paper.ProjectiveExchange
