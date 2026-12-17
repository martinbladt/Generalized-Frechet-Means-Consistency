module

public import PHI1Paper.TreeEquivariantExistence

@[expose] public section

/-! # The canonical source Gram matrix and sharp-dimensional upper bound

The actual upper-triangle coordinate map embeds the whole cone in N
coordinates. Its centered Gram matrix is invariant under every leaf
permutation. Removing the nonzero height axis therefore gives a fully
equivariant projective realization in N-1 coordinates, without choosing
a basis for the sum-zero hyperplane.
-/

namespace PHI1Paper.CanonicalSourceEmbedding

open PhiMeans.ChoiceFree PHI1ACFree
open SourceCentering SourceConeMetric SourceMetric SourceEuclidean
open PHI1Choice.FiniteGram PSDGram
open GeneralTreeGram ProjectiveGramClassification ProperTreeCoordinates TreeRayPoints
open GeneralConeGram ConeAxis ConeGramClassification ConeFiniteGram ConeRankShift
open ProperTreeSymmetry ConeAmbientClassification TreeEquivariantExistence
open FiniteCoordinateSpan SharpGramFactor

local instance : IsOrderedRing CutReal := CutScalars.orderedRing
local instance (priority := 3000) leafGroup (n : ℕ) : Group (Equiv.Perm (Fin n)) :=
  leafPermutationGroup n

def cone (n : ℕ) : ConeTree n → Fin (upperPairs n).length → CutReal :=
  fun x => upperCoordinates x.val

theorem cone_injective (n : ℕ) : Function.Injective (cone n) := by
  intro x y h
  exact Subtype.ext (upperCoordinates_injective x.val y.val
    x.property.1 y.property.1 x.property.2.1 y.property.2.1 h)

theorem cone_global_distance (n : ℕ) (x y : ConeTree n) :
    CutEuclidean.distanceData.dist (cone n x) (cone n y)=SourceMetric.distance x.val y.val :=
  (distance_eq_upperCoordinates x.val y.val x.property.1 y.property.1
    x.property.2.1 y.property.2.1).symm

theorem cone_full_cells (n : ℕ) : PreservesFullConeCells (cone n) :=
  fun _ _ _ _ _ _ => cone_global_distance n _ _

theorem cone_origin (n : ℕ) : cone n (origin n)=0 := rfl

theorem cone_feasible_pair_dimension (n : ℕ) : ConeFeasible n (n.choose 2) := by
  rw [← upperPairs_length n]
  exact ⟨cone n,cone_injective n,cone_full_cells n,cone_origin n⟩

def rayMatrix (em : ∀ P : Prop, P ∨ ¬P) {n : ℕ} (hn : 2≤n)
    (i : Fin (ProperClusterIndex.size n)) : SourceCentering.Matrix CutReal n :=
  fun a b => (clusterPoint em hn i).val a b-(star em hn).val a b

theorem rayMatrix_diagonal (em : ∀ P : Prop, P ∨ ¬P) {n : ℕ} (hn : 2≤n)
    (i : Fin (ProperClusterIndex.size n)) (a : Fin n) : rayMatrix em hn i a a=0 := by
  change (clusterPoint em hn i).val a a-(star em hn).val a a=0
  rw [(clusterPoint em hn i).property.1.1 a,(star em hn).property.1.1 a,sub_self]

theorem rayMatrix_symmetric (em : ∀ P : Prop, P ∨ ¬P) {n : ℕ} (hn : 2≤n)
    (i : Fin (ProperClusterIndex.size n)) (a b : Fin n) :
    rayMatrix em hn i a b=rayMatrix em hn i b a := by
  change (clusterPoint em hn i).val a b-(star em hn).val a b=
    (clusterPoint em hn i).val b a-(star em hn).val b a
  rw [(clusterPoint em hn i).property.1.2.1 a b,(star em hn).property.1.2.1 a b]

theorem rayMatrix_relabel (em : ∀ P : Prop, P ∨ ¬P) {n : ℕ} (hn : 2≤n)
    (σ : Equiv.Perm (Fin n)) (i : Fin (ProperClusterIndex.size n)) :
    rayMatrix em hn (indexPermutation σ i)=TreeClusterGeometry.relabel σ (rayMatrix em hn i) := by
  have hc := congrArg Subtype.val (relabel_clusterPoint em hn σ i)
  have hs := congrArg Subtype.val (projectiveRelabel_star em hn σ)
  change TreeClusterGeometry.relabel σ (clusterPoint em hn i).val=
    (clusterPoint em hn (indexPermutation σ i)).val at hc
  change TreeClusterGeometry.relabel σ (star em hn).val=(star em hn).val at hs
  funext a b
  change (clusterPoint em hn (indexPermutation σ i)).val a b-(star em hn).val a b=_
  rw [← hc,← hs]
  rfl

theorem matDot_relabel {n : ℕ} (σ : Equiv.Perm (Fin n))
    (x y : SourceCentering.Matrix CutReal n) :
    matDot (TreeClusterGeometry.relabel σ x) (TreeClusterGeometry.relabel σ y)=matDot x y :=
  NormalizedTreeSymmetry.matSum_relabel σ (fun i j => x i j*y i j)

def matrix (em : ∀ P : Prop, P ∨ ¬P) {n : ℕ} (hn : 2≤n) : ProperMatrix n :=
  gram (coneRayImages em hn (cone n))

theorem matrix_eq_ray_coordinates (em : ∀ P : Prop, P ∨ ¬P) {n : ℕ} (hn : 2≤n)
    (i j : Fin (ProperClusterIndex.size n)) :
    matrix em hn i j=dot (upperCoordinates (rayMatrix em hn i))
      (upperCoordinates (rayMatrix em hn j)) := rfl

theorem matrix_invariant (em : ∀ P : Prop, P ∨ ¬P) {n : ℕ} (hn : 2≤n)
    (σ : Equiv.Perm (Fin n)) : PSDPermutations.Invariant (matrix em hn) (indexPermutation σ) := by
  intro i j
  apply NormalizedCompletion.nat_left_cancel (by decide : 0<2)
  rw [Nat.cast_ofNat]
  rw [matrix_eq_ray_coordinates,matrix_eq_ray_coordinates]
  rw [← matDot_upperCoordinates _ _ (rayMatrix_diagonal em hn _)
      (rayMatrix_symmetric em hn _) (rayMatrix_symmetric em hn _),
    ← matDot_upperCoordinates _ _ (rayMatrix_diagonal em hn _)
      (rayMatrix_symmetric em hn _) (rayMatrix_symmetric em hn _),
    rayMatrix_relabel,rayMatrix_relabel,matDot_relabel]

theorem matrix_valid_and_rank_bound (em : ∀ P : Prop, P ∨ ¬P) {n : ℕ} (hn : 2≤n) :
    PositiveSemidefinite (matrix em hn) ∧ RankAtMost (matrix em hn) (n.choose 2-1) ∧
      CompatibleEntries (matrix em hn) ∧ NoCompatibleCollisions (matrix em hn) := by
  have hall := (exists_actual_injective_full_cone_map_iff em hn (matrix em hn)).mp
    ⟨cone n,cone_injective n,cone_full_cells n,cone_origin n,fun _ _ => rfl⟩
  have hr : RankAtMost (augmented (matrix em hn)) ((n.choose 2-1)+1) := by
    have hlen : (upperPairs n).length=(n.choose 2-1)+1 := by
      rw [upperPairs_length]
      have hp := Nat.choose_pos hn
      omega
    exact hlen ▸ hall.2.1
  exact ⟨hall.1,(augmented_rankAtMost_succ_iff em hn (matrix em hn)).mp hr,
    hall.2.2.1,hall.2.2.2⟩

theorem projective_feasible_pair_dimension (em : ∀ P : Prop, P ∨ ¬P)
    {n : ℕ} (hn : 2≤n) : ProjectiveFeasible em hn (n.choose 2-1) := by
  obtain ⟨f,hi,hf,h0,_⟩ := (exists_actual_injective_full_cell_map_iff em hn (matrix em hn)).mpr
    (matrix_valid_and_rank_bound em hn)
  exact ⟨f,hi,hf,h0⟩

theorem projective_equivariant_pair_dimension (em : ∀ P : Prop, P ∨ ¬P)
    {n : ℕ} (hn : 2≤n) (Γ : Subgroup (Equiv.Perm (Fin n))) :
    ProjectiveEquivariantRealization em hn Γ (matrix em hn) (n.choose 2-1) := by
  have h := matrix_valid_and_rank_bound em hn
  exact (projective_equivariant_realization_iff em hn Γ (matrix em hn)).mpr
    ⟨h.1,h.2.1,h.2.2.1,h.2.2.2,fun σ => matrix_invariant em hn σ.val⟩

theorem cone_equivariant_pair_dimension (em : ∀ P : Prop, P ∨ ¬P)
    {n : ℕ} (hn : 2≤n) (Γ : Subgroup (Equiv.Perm (Fin n))) :
    ConeEquivariantRealization em hn Γ (matrix em hn) (n.choose 2) := by
  have h := (prescribed_group_dimension_shift em hn Γ (matrix em hn)).mpr
    (projective_equivariant_pair_dimension em hn Γ)
  have he : n.choose 2-1+1=n.choose 2 := by
    have hp := Nat.choose_pos hn
    omega
  exact he ▸ h

theorem projective_group_feasible_pair_dimension (em : ∀ P : Prop, P ∨ ¬P)
    {n : ℕ} (hn : 2≤n) (Γ : Subgroup (Equiv.Perm (Fin n))) :
    ProjectiveGroupFeasible em hn Γ (n.choose 2-1) :=
  ⟨matrix em hn,projective_equivariant_pair_dimension em hn Γ⟩

theorem cone_group_feasible_pair_dimension (em : ∀ P : Prop, P ∨ ¬P)
    {n : ℕ} (hn : 2≤n) (Γ : Subgroup (Equiv.Perm (Fin n))) :
    ConeGroupFeasible em hn Γ (n.choose 2) :=
  ⟨matrix em hn,cone_equivariant_pair_dimension em hn Γ⟩

end PHI1Paper.CanonicalSourceEmbedding
