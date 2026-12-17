module

public import PHI1Paper.PositiveDefiniteFullRank
public import PHI1Paper.TreeEquivariantExistence
public import PHI1Paper.TreeTopologicalEmbeddings
public import PHI1ACFree.AtomSymmetry

@[expose] public section

/-! # Exact rank and symmetric realizations of the explicit completion

The indexed quadratic form is identified with the all-mask finite sum,
so strict positivity is inherited from the actual integer atom construction.
The exact rank and the resulting target dimensions are then conclusions.
-/

namespace PHI1Paper.ProperCompletionRank
open PhiMeans.ChoiceFree PHI1ACFree
open MaskAlgebra TreeAtoms SourceCentering
open PHI1Choice.FiniteGram PHI1Equivariance.PermutationRepresentation
open PSDGram ProperTreeCoordinates GeneralTreeGram SharpGramFactor
open ProperTreeSymmetry TreeEquivariantExistence

local instance : IsOrderedRing CutReal := CutScalars.orderedRing
local instance (priority := 3000) (n : ℕ) : Group (Equiv.Perm (Fin n)) :=
  TreeEquivariantExistence.leafGroup n

def matrix (n : ℕ) : ProperMatrix n := IndexedCompletion.familyMatrix (@cluster n)

def extendScalars {n : ℕ} (a : Fin (ProperClusterIndex.size n) → CutReal) : Mask n → CutReal :=
  fun A => if hA : Proper A then a (clusterIndex A hA) else 0

theorem extendScalars_cluster {n : ℕ} (a : Fin (ProperClusterIndex.size n) → CutReal)
    (i : Fin (ProperClusterIndex.size n)) : extendScalars a (cluster i)=a i := by
  rw [extendScalars,dif_pos (cluster_proper i),clusterIndex_cluster]

theorem extendScalars_support {n : ℕ} (a : Fin (ProperClusterIndex.size n) → CutReal) :
    ProperSupport (extendScalars a) := by
  intro A hA
  exact dif_neg hA

theorem extendScalars_nonzero {n : ℕ} (a : Fin (ProperClusterIndex.size n) → CutReal)
    (ha : a≠0) : extendScalars a≠0 := by
  intro hz
  apply ha
  funext i
  have h := congrFun hz (cluster i)
  rwa [extendScalars_cluster] at h

theorem form_matrix_eq_quadratic {n : ℕ} (a : Fin (ProperClusterIndex.size n) → CutReal) :
    form (matrix n) a a=quadratic NormalizedCompletion.completion (extendScalars a) := by
  rw [form_nested,IndexedCompletion.dot_eq_finSum]
  have hi (i : Fin (ProperClusterIndex.size n)) :
      dot (matrix n i) a=
      sum (fun B => extendScalars a B*NormalizedCompletion.completion (cluster i) B) := by
    rw [IndexedCompletion.dot_eq_finSum]
    calc
      _ = finSum (fun j : Fin (ProperClusterIndex.size n) =>
          extendScalars a (cluster j)*NormalizedCompletion.completion (cluster i) (cluster j)) := by
        apply congrArg finSum
        funext j
        rw [extendScalars_cluster]
        exact mul_comm _ _
      _ = _ := sum_proper (fun B => extendScalars a B*NormalizedCompletion.completion (cluster i) B) (by
        intro B hB
        rw [extendScalars_support a B hB,zero_mul])
  calc
    _ = finSum (fun i : Fin (ProperClusterIndex.size n) => extendScalars a (cluster i)*
        sum (fun B => extendScalars a B*NormalizedCompletion.completion (cluster i) B)) := by
      apply congrArg finSum
      funext i
      rw [extendScalars_cluster,hi i]
    _ = _ := sum_proper (fun A => extendScalars a A*
        sum (fun B => extendScalars a B*NormalizedCompletion.completion A B)) (by
      intro A hA
      rw [extendScalars_support a A hA,zero_mul])

theorem matrix_positive (em : ∀ P : Prop, P ∨ ¬P) {n : ℕ} (hn : 2≤n)
    (a : Fin (ProperClusterIndex.size n) → CutReal) (ha : a≠0) :
    0<form (matrix n) a a := by
  rw [form_matrix_eq_quadratic]
  exact NormalizedCompletion.completion_positive em hn _
    (extendScalars_support a) (extendScalars_nonzero a ha)

theorem matrix_psd (em : ∀ P : Prop, P ∨ ¬P) {n : ℕ} (hn : 2≤n) :
    PositiveSemidefinite (matrix n) := IndexedCompletion.familyMatrix_psd em hn _

theorem matrix_hasRank (em : ∀ P : Prop, P ∨ ¬P) {n : ℕ} (hn : 2≤n) :
    HasRank (matrix n) (ProperClusterIndex.size n) :=
  PositiveDefiniteFullRank.positiveDefinite_hasRank em _ (matrix_positive em hn)

theorem matrix_rank_formula (em : ∀ P : Prop, P ∨ ¬P) {n : ℕ} (hn : 2≤n) :
    HasRank (matrix n) (2^n-n-2) := by
  rw [← ProperClusterIndex.size_eq hn]
  exact matrix_hasRank em hn

theorem augmented_rank_formula (em : ∀ P : Prop, P ∨ ¬P) {n : ℕ} (hn : 2≤n) :
    HasRank (ConeFiniteGram.augmented (matrix n)) ((2^n-n-2)+1) :=
  ConeRankShift.augmented_hasRank em hn _ (matrix_rank_formula em hn)

theorem matrix_compatible {n : ℕ} : CompatibleEntries (matrix n) := fun _ _ _ => rfl

theorem matrix_no_collisions (em : ∀ P : Prop, P ∨ ¬P) {n : ℕ} (hn : 2≤n) :
    NoCompatibleCollisions (matrix n) := by
  intro a b _ _ hz
  rcases em (a=b) with hab | hab
  · exact hab
  · have hnz : a-b≠0 := fun h => hab (sub_eq_zero.mp h)
    have hp := matrix_positive em hn (a-b) hnz
    rw [hz] at hp
    exact False.elim ((lt_irrefl _) hp)

theorem matrix_invariant {n : ℕ} (σ : Equiv.Perm (Fin n)) :
    PSDPermutations.Invariant (matrix n) (indexPermutation σ) := by
  intro i j
  change NormalizedCompletion.completion (cluster (indexPermutation σ i))
    (cluster (indexPermutation σ j))=NormalizedCompletion.completion (cluster i) (cluster j)
  rw [cluster_indexPermutation,cluster_indexPermutation,AtomSymmetry.completion_relabel]

/-- The explicit completion has fully equivariant realizations precisely
in dimensions at least its computed rank, for every supplied subgroup. -/
theorem projective_completion_dimension_iff
    (em : ∀ P : Prop, P ∨ ¬P) {n d : ℕ} (hn : 2≤n)
    (Γ : Subgroup (Equiv.Perm (Fin n))) :
    ProjectiveEquivariantRealization em hn Γ (matrix n) d ↔ 2^n-n-2≤d := by
  rw [projective_equivariant_realization_iff]
  constructor
  · intro h
    exact (rankAtMost_iff_of_hasRank _ (matrix_rank_formula em hn)).mp h.2.1
  · intro hd
    exact ⟨matrix_psd em hn,
      (rankAtMost_iff_of_hasRank _ (matrix_rank_formula em hn)).mpr hd,
      matrix_compatible,matrix_no_collisions em hn,fun σ => matrix_invariant σ.val⟩

theorem cone_completion_dimension_iff
    (em : ∀ P : Prop, P ∨ ¬P) {n d : ℕ} (hn : 2≤n)
    (Γ : Subgroup (Equiv.Perm (Fin n))) :
    ConeEquivariantRealization em hn Γ (matrix n) d ↔ (2^n-n-2)+1≤d := by
  rw [cone_equivariant_realization_iff]
  constructor
  · intro h
    exact (rankAtMost_iff_of_hasRank _ (augmented_rank_formula em hn)).mp h.2.1
  · intro hd
    exact ⟨matrix_psd em hn,
      (rankAtMost_iff_of_hasRank _ (augmented_rank_formula em hn)).mpr hd,
      matrix_compatible,matrix_no_collisions em hn,fun σ => matrix_invariant σ.val⟩

end PHI1Paper.ProperCompletionRank
