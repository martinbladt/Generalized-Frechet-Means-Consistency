module

public import PHI1Paper.CanonicalSourceEmbedding
public import PHI1Paper.TreeAmbientNormalization

@[expose] public section

/-! # Global ambient-distance isometries of the actual tree sources

The source distance in this file is the upper-triangle Euclidean chord
distance. It is not the intrinsic path distance. Preserving every chord
distance forces the canonical Gram matrix with no symmetry assumption.
-/

namespace PHI1Paper.GlobalSourceIsometries

open PhiMeans.ChoiceFree PHI1ACFree
open PHI1Choice.FiniteGram PSDGram
open SourceCentering SourceMetric SourceConeMetric SourceEuclidean
open ProperTreeCoordinates GeneralTreeGram TreeRayPoints ProjectiveGramClassification
open GeneralConeGram ConeAxis ConeGramClassification ConeFiniteGram
open ProperTreeSymmetry FiniteOrthogonalCongruence ProjectiveAmbientClassification
open ConeAmbientClassification TreeAmbientNormalization

def ProjectiveGlobal {n q : ℕ} (f : ProjectiveTree n → Coordinates q) : Prop :=
  ∀ x y, CutEuclidean.distanceData.dist (f x) (f y)=SourceMetric.distance x.val y.val

def ConeGlobal {n q : ℕ} (J : ConeTree n → Coordinates q) : Prop :=
  ∀ x y, CutEuclidean.distanceData.dist (J x) (J y)=SourceMetric.distance x.val y.val

theorem projective_global_full_cells {n q : ℕ} {f : ProjectiveTree n → Coordinates q}
    (hf : ProjectiveGlobal f) : PreservesFullCells f := fun _ _ _ _ _ _ => hf _ _

theorem cone_global_full_cells {n q : ℕ} {J : ConeTree n → Coordinates q}
    (hJ : ConeGlobal J) : PreservesFullConeCells J := fun _ _ _ _ _ _ => hJ _ _

def projective (em : ∀ P : Prop, P ∨ ¬P) {n : ℕ} (hn : 2≤n) :
    ProjectiveTree n → Coordinates (upperPairs n).length :=
  centeredSlice em hn (CanonicalSourceEmbedding.cone n)

theorem projective_star (em : ∀ P : Prop, P ∨ ¬P) {n : ℕ} (hn : 2≤n) :
    projective em hn (star em hn)=0 := centeredSlice_star em hn _

theorem projective_global (em : ∀ P : Prop, P ∨ ¬P) {n : ℕ} (hn : 2≤n) :
    ProjectiveGlobal (projective em hn) := by
  intro x y
  exact (distance_sub_same _ _ _).trans
    (CanonicalSourceEmbedding.cone_global_distance n (includeProjective x) (includeProjective y))

theorem projective_ray_gram (em : ∀ P : Prop, P ∨ ¬P) {n : ℕ} (hn : 2≤n) :
    gram (rayImages em hn (projective em hn))=CanonicalSourceEmbedding.matrix em hn := rfl

theorem projective_gram_of_global (em : ∀ P : Prop, P ∨ ¬P) {n q : ℕ} (hn : 2≤n)
    (f : ProjectiveTree n → Coordinates q) (hf : ProjectiveGlobal f)
    (h0 : f (star em hn)=0) :
    ∀ i j, gram (rayImages em hn f) i j=CanonicalSourceEmbedding.matrix em hn i j := by
  intro i j
  have hdist (x y : ProjectiveTree n) := (hf x y).trans (projective_global em hn x y).symm
  have hi := hdist (clusterPoint em hn i) (star em hn)
  have hj := hdist (clusterPoint em hn j) (star em hn)
  rw [h0,projective_star] at hi hj
  exact dot_eq_of_three_distances _ _ _ _ hi hj
    (hdist (clusterPoint em hn i) (clusterPoint em hn j))

theorem projective_global_iff_canonical_gram (em : ∀ P : Prop, P ∨ ¬P)
    {n q : ℕ} (hn : 2≤n) (f : ProjectiveTree n → Coordinates q)
    (hf : PreservesFullCells f) (h0 : f (star em hn)=0) :
    ProjectiveGlobal f ↔
      ∀ i j, gram (rayImages em hn f) i j=CanonicalSourceEmbedding.matrix em hn i j := by
  constructor
  · intro h
    exact projective_gram_of_global em hn f h h0
  · intro hGram x y
    exact (equal_ray_gram_preserves_all_target_distances em hn f (projective em hn)
      hf (projective_global_full_cells (projective_global em hn)) h0 (projective_star em hn)
      hGram x y).trans (projective_global em hn x y)

theorem projectiveCentered_global_iff (em : ∀ P : Prop, P ∨ ¬P) {n q : ℕ}
    (hn : 2≤n) (f : ProjectiveTree n → Coordinates q) :
    ProjectiveGlobal (projectiveCentered em hn f) ↔ ProjectiveGlobal f := by
  constructor <;> intro hf x y
  · have h := hf x y
    change CutEuclidean.distanceData.dist (f x-f (star em hn)) (f y-f (star em hn))=_ at h
    rwa [distance_sub_same] at h
  · change CutEuclidean.distanceData.dist (f x-f (star em hn)) (f y-f (star em hn))=_
    rw [distance_sub_same]
    exact hf x y

theorem projective_global_affine_congruence (em : ∀ P : Prop, P ∨ ¬P)
    {n q : ℕ} (hn : 2≤n) (f g : ProjectiveTree n → Coordinates q)
    (hf : ProjectiveGlobal f) (hg : ProjectiveGlobal g) :
    ∃ T : Coordinates q ≃ₗ[CutReal] Coordinates q,
      PreservesPairing T ∧ ∀ x, g x=g (star em hn)+T (f x-f (star em hn)) := by
  apply (projective_affine_congruence_iff_gram em hn f g
    (projective_global_full_cells hf) (projective_global_full_cells hg)).mpr
  have hF := projective_gram_of_global em hn (projectiveCentered em hn f)
    ((projectiveCentered_global_iff em hn f).mpr hf) (projectiveCentered_star em hn f)
  have hG := projective_gram_of_global em hn (projectiveCentered em hn g)
    ((projectiveCentered_global_iff em hn g).mpr hg) (projectiveCentered_star em hn g)
  exact fun i j => (hF i j).trans (hG i j).symm

theorem cone_gram_of_global (em : ∀ P : Prop, P ∨ ¬P) {n q : ℕ} (hn : 2≤n)
    (J : ConeTree n → Coordinates q) (hJ : ConeGlobal J) :
    ∀ i j, gram (coneRayImages em hn J) i j=CanonicalSourceEmbedding.matrix em hn i j := by
  apply projective_gram_of_global em hn (centeredSlice em hn J)
  · intro x y
    exact (distance_sub_same _ _ _).trans (hJ (includeProjective x) (includeProjective y))
  · exact centeredSlice_star em hn J

theorem equal_cone_ray_gram_preserves_all_target_distances (em : ∀ P : Prop, P ∨ ¬P)
    {n q r : ℕ} (hn : 2≤n)
    (J : ConeTree n → Coordinates q) (K : ConeTree n → Coordinates r)
    (hJ : PreservesFullConeCells J) (hK : PreservesFullConeCells K)
    (hJ0 : J (origin n)=0) (hK0 : K (origin n)=0)
    (hGram : ∀ i j, gram (coneRayImages em hn J) i j=gram (coneRayImages em hn K) i j)
    (x y : ConeTree n) :
    CutEuclidean.distanceData.dist (J x) (J y)=CutEuclidean.distanceData.dist (K x) (K y) := by
  have hGJ := gram_axis_family hn (gram (coneRayImages em hn J)) _ _
    (cone_map_axis_conditions em hn J hJ hJ0) (fun _ _ => rfl)
  have hGK := gram_axis_family hn (gram (coneRayImages em hn J)) _ _
    (cone_map_axis_conditions em hn K hK hK0) (fun i j => (hGram i j).symm)
  have hh := CutEuclideanGram.equal_gram_preserves_distances
    (axisFamily em hn J) (axisFamily em hn K)
    (fun i j => (hGJ i j).trans (hGK i j).symm)
    (Fin.cases (mass x.val) (coordinates x.val))
    (Fin.cases (mass y.val) (coordinates y.val))
  have hJe := full_cone_map_reconstruction em hn J hJ hJ0
  have hKe := full_cone_map_reconstruction em hn K hK hK0
  rw [hJe,hKe]
  exact hh

theorem cone_global_iff_canonical_gram (em : ∀ P : Prop, P ∨ ¬P)
    {n q : ℕ} (hn : 2≤n) (J : ConeTree n → Coordinates q)
    (hJ : PreservesFullConeCells J) (hJ0 : J (origin n)=0) :
    ConeGlobal J ↔
      ∀ i j, gram (coneRayImages em hn J) i j=CanonicalSourceEmbedding.matrix em hn i j := by
  constructor
  · exact cone_gram_of_global em hn J
  · intro hGram x y
    exact (equal_cone_ray_gram_preserves_all_target_distances em hn J
      (CanonicalSourceEmbedding.cone n) hJ (CanonicalSourceEmbedding.cone_full_cells n)
      hJ0 (CanonicalSourceEmbedding.cone_origin n) hGram x y).trans
      (CanonicalSourceEmbedding.cone_global_distance n x y)

theorem cone_global_affine_congruence (em : ∀ P : Prop, P ∨ ¬P)
    {n q : ℕ} (hn : 2≤n) (J K : ConeTree n → Coordinates q)
    (hJ : ConeGlobal J) (hK : ConeGlobal K) :
    ∃ T : Coordinates q ≃ₗ[CutReal] Coordinates q,
      PreservesPairing T ∧ ∀ x, K x=K (origin n)+T (J x-J (origin n)) := by
  apply (cone_affine_congruence_iff_gram em hn J K
    (cone_global_full_cells hJ) (cone_global_full_cells hK)).mpr
  exact fun i j => (cone_gram_of_global em hn J hJ i j).trans
    (cone_gram_of_global em hn K hK i j).symm

theorem cone_global_injective {n q : ℕ} (J : ConeTree n → Coordinates q)
    (hJ : ConeGlobal J) : Function.Injective J := by
  intro x y hxy
  apply CanonicalSourceEmbedding.cone_injective n
  apply (CutEuclidean.distanceData.eq_zero_iff _ _).mp
  rw [CanonicalSourceEmbedding.cone_global_distance,← hJ,hxy]
  exact (CutEuclidean.distanceData.eq_zero_iff _ _).mpr rfl

theorem projective_global_injective {n q : ℕ} (f : ProjectiveTree n → Coordinates q)
    (hf : ProjectiveGlobal f) : Function.Injective f := by
  intro x y hxy
  have hd : CutEuclidean.distanceData.dist
      (CanonicalSourceEmbedding.cone n (includeProjective x))
      (CanonicalSourceEmbedding.cone n (includeProjective y))=0 := by
    rw [CanonicalSourceEmbedding.cone_global_distance]
    change SourceMetric.distance x.val y.val=0
    rw [← hf,hxy]
    exact (CutEuclidean.distanceData.eq_zero_iff _ _).mpr rfl
  have he := CanonicalSourceEmbedding.cone_injective n
    ((CutEuclidean.distanceData.eq_zero_iff _ _).mp hd)
  exact Subtype.ext (congrArg (fun z : ConeTree n => z.val) he)

end PHI1Paper.GlobalSourceIsometries
