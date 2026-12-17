module
public import CutLocus47.ProjectiveGeodesic
public import CutLocus47.ProjectiveConcrete
@[expose] public noncomputable section
namespace CutLocus47.ProjectiveNoChoice
open Calculus Scalar Ambient Affine Fields CutLocus47.ProjectiveNoChoice.Basis Lee.Topology.ChoiceFree OpenAtlas
set_option linter.unusedSectionVars false
set_option linter.overlappingInstances false
attribute [local instance] finEnumeration
attribute [local instance 2150] modelSpace
local instance (priority := 2100) subSpace {X : Type} [TopologicalSpace X] (S : Set X) :
    TopologicalSpace S := subspaceTopology S

namespace Manifold
section General
variable {R K J : Type} [CommRing R] [ScalarOrder R] [IsStrictOrderedRing R]
  [IsOrderedRing R] [AddLeftStrictMono R] [AddRightStrictMono R]
  [Reciprocal R] [SupSet R] [Scalar.Complete R] [TopologicalSpace R]
  [IntervalBasis R] [Ring K] [StarRing K] [Algebra R K] [TopologicalSpace K]
  {D : Parts R K} (B : Components D J) [Collect J] [Listing J] [DecidableEq J]

/-- Finite real chart domains, continuous divided differences of every order,
and a smooth embedded metric with its section connection. The exponential
here is defined through the metric test for covariant acceleration. -/
structure Laws (n : ℕ) : Prop where
  hausdorff : Basis.Hausdorff (image n K R)
  countable_basis : Nonempty (EnumeratedBasis (image n K R))
  cover : ∀ p, ∃ i, p ∈ (atlas B n).source i
  open_charts : ∀ i, IsOpen ((atlas B n).source i)
  compatible : Compatible (atlas B n) (fun _ => modelSpace n J R)
  topology : subspaceTopology (image n K R) = atlasTopology (atlas B n) (fun _ => modelSpace n J R)
  domain : ∀ i p, p ∈ (atlas B n).source i ↔ ¬metricCut D (put (P (Affine.axis K i))) p.val
  smooth : ∀ i j k, Smooth ((atlas B n).overlap i j) (fun x => Affine.change B i j x k)
  transitions : ∀ i j v, (atlas B n).transition i j v = Affine.change B i j v.val
  immersion : ∀ i : Fin (n+1), ∃ d r, ChartDerivative B i d r
  exists_unique : ∃! C, IsLeviCivita B n C
  projected : IsLeviCivita B n (connection B)
  acceleration : ∀ z v w j : R → Mat (Fin (n+1)) K, (∀ t, z t ∈ image n K R) → Derives z v →
    (∀ t, Tangent (z t) (w t)) → Derives w j →
    ∀ t a, Along B z v w t a ↔ a = off (z t) (j t)
  geodesics : ∀ z v j : R → Mat (Fin (n+1)) K, (∀ t, z t ∈ image n K R) →
    Derives z v → Derives v j → (Geodesic B z v ↔ Solution z v j)
  exponential : ∀ p ∈ image n K R, ∀ V, Tangent p V → ∀ q,
    ExpLC B p V q ↔ Maps.exponential D p V = q
  cut : ∀ p ∈ image n K R, ∀ q, CutLC B p q ↔ metricCut D p q
  orthogonal : ∀ x : Fin (n+1) → K, corr x x = 1 → {q | CutLC B (put (P x)) q} =
    {q | ∃ y : Fin (n+1) → K, corr y y = 1 ∧ corr x y = 0 ∧ put (P y) = q}
  sphere : ∀ p ∈ image n K R, {q | CutLC B p q} =
    Maps.exponential D p '' {V | Tangent p V ∧ magnitude D V = Rotation.half (Rotation.pi R)}
  fixed : ∀ x : Fin (n+1) → K, corr x x = 1 → {q | CutLC B (put (P x)) q} =
    {q | q ∈ image n K R ∧ q ≠ put (P x) ∧ Symmetry.reflect (put (P x)) q = q}
  lengths : Geometry D (Fin (n+1))
  logarithms : Maps.Laws D (Fin (n+1))

variable [PathActions R K] [PathProduct R K] [ContinuousStar K] [Separated K]

theorem laws (em : ∀ p : Prop, p ∨ ¬p) (e : J ↪ ℕ) (b : EnumeratedBasis R) (n : ℕ) :
    Laws B n := by
  refine ⟨Basis.hausdorff em n,⟨projectiveBasis B e b n⟩,chart_cover B,source_open B,
    Affine.compatible B n,topology_eq B n,chart_domain B,overlap_smooth B,transition_formula B,
    chart_derivative B,Fields.unique B n,levi B n,
    fun _ _ _ _ hm hz hw hj => along_iff B hm hz hw hj,
    fun _ _ _ hm hz hj => geodesic_iff B hm hz hj,fun _ hp _ hv => exp_formula B hp hv,
    fun _ hp => Fields.cut_iff B hp,fun _ hx => Fields.full_cut B hx,?_,
    fun _ hx => cut_fixed B hx,geometry D,Maps.laws D⟩
  intro p hp
  exact (Set.ext (fun q => Fields.cut_iff B hp q)).trans (Maps.cut_sphere D hp)
end General

section Families
variable (R : Type) [CommRing R] [ScalarOrder R] [IsStrictOrderedRing R]
  [IsOrderedRing R] [AddLeftStrictMono R] [AddRightStrictMono R] [Reciprocal R]
  [SupSet R] [Scalar.Complete R]

variable (em : ∀ p : Prop, p ∨ ¬p) (b : @EnumeratedBasis R (intervalSpace R))
include em b

theorem real_projective (n : ℕ) :
    letI := intervalSpace R
    letI := interval_basis R
    letI : StarRing R := starRingOfComm
    letI : TrivialStar R := ⟨fun _ => rfl⟩
    letI := finEnumeration (n+1)
    Laws (realComponents R) n := by
  let := intervalSpace R
  let := interval_basis R
  let : StarRing R := starRingOfComm
  let : TrivialStar R := ⟨fun _ => rfl⟩
  let := finEnumeration (n+1)
  let : ContinuousStar R := ⟨⟨fun _ h => h⟩⟩
  let : Separated R := separated
  let : PathActions R R := scalar_actions
  let : PathProduct R R := scalar_product
  exact laws (realComponents R) em codeUnit b n

theorem complex_projective (n : ℕ) :
    letI := intervalSpace R
    letI := interval_basis R
    letI := complexSpace (R := R)
    letI := finEnumeration (n+1)
    Laws (complexComponents R) n := by
  let := intervalSpace R
  let := interval_basis R
  let := complexSpace (R := R)
  let := finEnumeration (n+1)
  let : ContinuousStar (CPlane R) := complex_star
  let : Separated (CPlane R) := complex_sep
  let : PathActions R (CPlane R) := complex_actions
  let : PathProduct R (CPlane R) := complex_product_cont
  exact laws (complexComponents R) em codeBool b n

theorem quaternionic_projective (n : ℕ) :
    letI := intervalSpace R
    letI := interval_basis R
    letI := quaternionSpace (R := R)
    letI := finEnumeration (n+1)
    Laws (quaternionComponents R) n := by
  let := intervalSpace R
  let := interval_basis R
  let := quaternionSpace (R := R)
  let := finEnumeration (n+1)
  let : ContinuousStar (Quaternion R) := quaternion_star
  let : Separated (Quaternion R) := quaternion_sep
  let : PathActions R (Quaternion R) := quaternion_actions
  let : PathProduct R (Quaternion R) := quaternion_product_cont
  exact laws (quaternionComponents R) em (Lee.Constructive.CountableCoding.productEmbedding codeBool codeBool) b n

end Families
end Manifold

namespace RealModel
open PhiMeans.ChoiceFree
local notation "C" => CutReal
variable (em : ∀ p : Prop, p ∨ ¬ p)

/-- Simultaneous smooth metric, section connection, exponential and cut
theorem for the cut-real models of all three projective families. -/
theorem projective_manifolds (n : ℕ) :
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
    Manifold.Laws (realComponents C) n ∧
    Manifold.Laws (complexComponents C) n ∧
    Manifold.Laws (quaternionComponents C) n := by
  let := order em
  let := strict em
  let := supSet em
  let := complete em
  let := left_strict (R := C)
  let := right_strict (R := C)
  let := weak_order (R := C)
  let := inverse RealModel.split
  exact ⟨Manifold.real_projective C em (cutBasis em) n,Manifold.complex_projective C em (cutBasis em) n,
    Manifold.quaternionic_projective C em (cutBasis em) n⟩

end RealModel
end CutLocus47.ProjectiveNoChoice
