module
public import PHI1Paper.ProjectiveManifolds
public import CutLocus47.ProjectiveSmoothDistance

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



open Filter Topology
variable [PathActions R K] [PathProduct R K] [ContinuousStar K] [Separated K]
attribute [local instance 2150] modelSpace

/-- The half-square gradient exists exactly away from the farthest
sphere in the PHI1 path metric. The chart test is for the full square. -/
def SquareRegularity (n : ℕ) : Prop :=
  ∀ p q : Space R K (Fin (n+1)),
    let l := Rotation.half (Rotation.pi R)
    let d := (metric D).dist p q
    (∀ v, Series.EnergyGradient D p.val q.val v ↔ d ≠ l ∧ v = -Maps.logarithm D q.val p.val) ∧
    ((∃ v, Series.EnergyGradient D p.val q.val v) ↔ d ≠ l) ∧
    ∀ i, 0 < pivot D i q.val →
      ((d = l) ↔ ¬ Series.PointTest (Series.distChart B p.val i) (direct B i q.val)) ∧
      ((d ≠ l) ↔ ∃ U ∈ 𝓝 (direct B i q.val), Smooth U (Series.distChart B p.val i))

theorem square_regularity {n : ℕ} (g : Series.Laws B n) (h : CutLengths B n) :
    SquareRegularity B n := by
  intro p q
  have e := (h p q).2.2
  have w (v) := (g.gradient _ p.property _ q.property v).trans
    (and_congr (not_congr e) Iff.rfl)
  refine ⟨w,⟨?_,fun k => ⟨_,(w _).mpr ⟨k,rfl⟩⟩⟩,?_⟩
  · rintro ⟨v,c⟩
    exact ((w v).mp c).1
  intro i a
  exact ⟨e.symm.trans (g.obstruction _ p.property _ q.property i a),
    (not_congr e.symm).trans (g.smooth_locus _ p.property _ q.property i a)⟩

end

open PhiMeans.ChoiceFree PhiMeans.ChoiceFree.PHI1 PhiMeans.ChoiceFree.PHI1.Hausdorff
open RealModel
local notation "C" => CutReal
variable (em : ∀ p : Prop, p ∨ ¬ p)

/-- The same metrics govern loss regularity and uniqueness of the
population centre for the three projective families. -/
theorem square_and_means (n : ℕ) (u v w : C) :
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
    letI : ContinuousStar C := ⟨⟨fun _ h => h⟩⟩
    letI : Separated C := separated
    letI : PathActions C C := scalar_actions
    letI : PathProduct C C := scalar_product
    letI : ContinuousStar (CPlane C) := complex_star
    letI : Separated (CPlane C) := complex_sep
    letI : PathActions C (CPlane C) := complex_actions
    letI : PathProduct C (CPlane C) := complex_product_cont
    letI : ContinuousStar (Quaternion C) := quaternion_star
    letI : Separated (Quaternion C) := quaternion_sep
    letI : PathActions C (Quaternion C) := quaternion_actions
    letI : PathProduct C (Quaternion C) := quaternion_product_cont
    SquareRegularity (realComponents C) n ∧
    SquareRegularity (complexComponents C) n ∧
    SquareRegularity (quaternionComponents C) n ∧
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
  letI : ContinuousStar C := ⟨⟨fun _ h => h⟩⟩
  letI : Separated C := separated
  letI : PathActions C C := scalar_actions
  letI : PathProduct C C := scalar_product
  letI : ContinuousStar (CPlane C) := complex_star
  letI : Separated (CPlane C) := complex_sep
  letI : PathActions C (CPlane C) := complex_actions
  letI : PathProduct C (CPlane C) := complex_product_cont
  letI : ContinuousStar (Quaternion C) := quaternion_star
  letI : Separated (Quaternion C) := quaternion_sep
  letI : PathActions C (Quaternion C) := quaternion_actions
  letI : PathProduct C (Quaternion C) := quaternion_product_cont

  obtain ⟨r,b,t⟩ := RealModel.projective_smooth em n
  obtain ⟨⟨_,x⟩,⟨_,y⟩,⟨_,z⟩,m⟩ := smooth_projective_means em n u v w
  exact ⟨square_regularity _ r x,square_regularity _ b y,square_regularity _ t z,m⟩

end PHI1Paper.ProjectiveExchange
