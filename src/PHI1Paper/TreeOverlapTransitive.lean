module

public import PHI1Paper.TreeThreeLeafModels
public import PHI1Paper.TreeFullSymmetry

@[expose] public section

/-! # The sharp dimension theorem under overlapping-pair transitivity

Only one orbit of unordered overlapping pair-cluster pairs is required for
the pair Gram argument. Triple transitivity is a sufficient condition.
The source action, subgroup membership and coherent realization conclusions
are all literal, and the three-leaf boundary is handled separately.
-/

namespace PHI1Paper.TreeOverlapTransitive

open PhiMeans.ChoiceFree PHI1ACFree
open MaskAlgebra MaskPermutations ClusterHeights SourceEuclidean SourceCentering NormalizedCompletion
open PHI1Choice.FiniteGram PHI1Equivariance.PermutationRepresentation PSDGram
open ProperTreeCoordinates GeneralTreeGram TreePairOrbits TreePairGramSource
open ProperTreeSymmetry TreeEquivariantExistence SharpGramFactor
open TreeBalancedCollision TreePairIncidence FiniteOrthogonalCongruence
open StructuredGramBounds StructuredGramRigidity TreePairStructuredMatrix
open TreeSymmetricPairBounds TreeClusterSaturation ConeRankShift

local instance : IsOrderedRing CutReal := CutScalars.orderedRing
local instance (priority := 3000) leafGroup (n : ℕ) : Group (Equiv.Perm (Fin n)) :=
  leafPermutationGroup n

/-- Transitivity on actual unordered pairs of distinct overlapping two-leaf
clusters, written by their common leaf and two exclusive leaves. -/
def OverlapTransitive {n : ℕ} (Γ : Subgroup (Equiv.Perm (Fin n))) : Prop :=
  ∀ a b c x y z : Fin n, a≠b → a≠c → b≠c → x≠y → x≠z → y≠z →
    ∃ σ : Γ,
      (relabel σ.val (pairMask a b)=pairMask x y ∧
        relabel σ.val (pairMask a c)=pairMask x z) ∨
      (relabel σ.val (pairMask a b)=pairMask x z ∧
        relabel σ.val (pairMask a c)=pairMask x y)

def TripleTransitive {n : ℕ} (Γ : Subgroup (Equiv.Perm (Fin n))) : Prop :=
  ∀ a b c x y z : Fin n, a≠b → a≠c → b≠c → x≠y → x≠z → y≠z →
    ∃ σ : Γ, σ.val a=x ∧ σ.val b=y ∧ σ.val c=z

theorem tripleTransitive_overlapTransitive {n : ℕ}
    (Γ : Subgroup (Equiv.Perm (Fin n))) (hΓ : TripleTransitive Γ) : OverlapTransitive Γ := by
  intro a b c x y z hab hac hbc hxy hxz hyz
  obtain ⟨σ,ha,hb,hc⟩ := hΓ a b c x y z hab hac hbc hxy hxz hyz
  refine ⟨σ,Or.inl ⟨?_,?_⟩⟩
  · rw [relabel_pairMask,ha,hb]
  · rw [relabel_pairMask,ha,hc]

theorem pair_entry_of_relabel {n : ℕ} (hn : 3≤n) (M : ProperMatrix n)
    (σ : Equiv.Perm (Fin n)) (hσ : PSDPermutations.Invariant M (indexPermutation σ))
    (a b c x y z : Fin n) (hab : a≠b) (hac : a≠c) (hxy : x≠y) (hxz : x≠z)
    (h1 : relabel σ (pairMask a b)=pairMask x y)
    (h2 : relabel σ (pairMask a c)=pairMask x z) :
    M (pairIndex hn a b hab) (pairIndex hn a c hac)=
      M (pairIndex hn x y hxy) (pairIndex hn x z hxz) := by
  have hi : indexPermutation σ (pairIndex hn a b hab)=pairIndex hn x y hxy := by
    apply cluster_injective
    rw [cluster_indexPermutation,cluster_pairIndex,cluster_pairIndex,h1]
  have hj : indexPermutation σ (pairIndex hn a c hac)=pairIndex hn x z hxz := by
    apply cluster_injective
    rw [cluster_indexPermutation,cluster_pairIndex,cluster_pairIndex,h2]
  have h := hσ (pairIndex hn a b hab) (pairIndex hn a c hac)
  rw [hi,hj] at h
  exact h.symm

theorem overlap_entry_equal {n : ℕ} (hn : 3≤n)
    (Γ : Subgroup (Equiv.Perm (Fin n))) (hΓ : OverlapTransitive Γ)
    (M : ProperMatrix n) (hs : Symmetric M)
    (hInv : ∀ σ : Γ, PSDPermutations.Invariant M (indexPermutation σ.val))
    (a b c x y z : Fin n) (hab : a≠b) (hac : a≠c) (hbc : b≠c)
    (hxy : x≠y) (hxz : x≠z) (hyz : y≠z) :
    M (pairIndex hn a b hab) (pairIndex hn a c hac)=
      M (pairIndex hn x y hxy) (pairIndex hn x z hxz) := by
  obtain ⟨σ,hσ⟩ := hΓ a b c x y z hab hac hbc hxy hxz hyz
  rcases hσ with ⟨h1,h2⟩ | ⟨h1,h2⟩
  · exact pair_entry_of_relabel hn M σ.val (hInv σ) a b c x y z hab hac hxy hxz h1 h2
  · exact (pair_entry_of_relabel hn M σ.val (hInv σ) a b c x z y hab hac hxz hxy h1 h2).trans
      (hs (pairIndex hn x z hxz) (pairIndex hn x y hxy))

theorem common_overlap_of_subgroup {n q : ℕ} (hn : 3≤n)
    (Γ : Subgroup (Equiv.Perm (Fin n))) (hΓ : OverlapTransitive Γ)
    (v : Fin (ProperClusterIndex.size n) → Fin q → CutReal)
    (hInv : ∀ σ : Γ, PSDPermutations.Invariant (gram v) (indexPermutation σ.val)) :
    ∃ b : CutReal, CommonPairOverlap hn v b := by
  let x : Fin n := ⟨0,by omega⟩
  let y : Fin n := ⟨1,by omega⟩
  let z : Fin n := ⟨2,by omega⟩
  have hxy : x≠y := by intro h; have hh := congrArg Fin.val h; dsimp [x,y] at hh; omega
  have hxz : x≠z := by intro h; have hh := congrArg Fin.val h; dsimp [x,z] at hh; omega
  have hyz : y≠z := by intro h; have hh := congrArg Fin.val h; dsimp [y,z] at hh; omega
  refine ⟨dot (pairVector hn v x y hxy) (pairVector hn v x z hxz),?_⟩
  intro a b c hab hac hbc
  rw [pairVector_gram,pairVector_gram]
  rw [overlap_entry_equal hn Γ hΓ (gram v) (fun i j => dot_comm (v i) (v j))
    hInv a b c x y z hab hac hbc hxy hxz hyz]

theorem three_leaf_invariance_full
    (Γ : Subgroup (Equiv.Perm (Fin 3))) (hΓ : OverlapTransitive Γ)
    (M : ProperMatrix 3) (hs : Symmetric M) (hc : CompatibleEntries M)
    (hInv : ∀ σ : Γ, PSDPermutations.Invariant M (indexPermutation σ.val)) :
    ∀ σ : Equiv.Perm (Fin 3), PSDPermutations.Invariant M (indexPermutation σ) := by
  have hn : 3≤3 := by decide
  let x := M (TreeThreeLeafSource.index 0) (TreeThreeLeafSource.index 1)
  let y := M (TreeThreeLeafSource.index 0) (TreeThreeLeafSource.index 2)
  let z := M (TreeThreeLeafSource.index 1) (TreeThreeLeafSource.index 2)
  have he := TreeThreeLeafClassification.matrix_parameterization M hs
    ((TreeThreeLeafSource.compatible_entries_iff_diagonal M).mp hc)
  have hxy : x=y := by
    have h := overlap_entry_equal hn Γ hΓ M hs hInv 2 1 0 1 2 0
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    exact h
  have hyz : y=z := by
    have h := overlap_entry_equal hn Γ hΓ M hs hInv 1 2 0 0 2 1
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    exact h
  change M=TreeThreeLeafSymmetries.sourceMatrix x y z at he
  rw [← hyz,← hxy] at he
  intro σ
  rw [he]
  exact TreeThreeLeafSymmetries.equal_entries_full_stabilizer x σ

theorem common_overlap_dimension_lower_bound (em : ∀ P : Prop, P ∨ ¬P)
    {n q : ℕ} (hn : 4≤n)
    (v : Fin (ProperClusterIndex.size n) → Fin q → CutReal)
    (hv : CompatibleEntries (gram v)) (hNo : NoCompatibleCollisions (gram v))
    (b : CutReal) (hb : CommonPairOverlap (by omega : 3≤n) v b) : n.choose 2-1≤q := by
  have hn3 : 3≤n := by omega
  have h := structured_dimension_pred em (indexedPairVectors hn3 v) incidence
    (1-2*(b+natInverse (n.choose 2))) (b+natInverse (n.choose 2)) (-natInverse (n.choose 2))
    (indexed_pair_structured hn3 v hv b hb)
    (four_leaf_lambda_positive em hn v hv hNo b hb)
    (overlap_shift_nonnegative em hn3 v hv b hb)
  simpa only [upperPairs_length] using h

theorem common_overlap_pair_gram_rigid (em : ∀ P : Prop, P ∨ ¬P)
    {n q : ℕ} (hn : 4≤n)
    (v : Fin (ProperClusterIndex.size n) → Fin q → CutReal)
    (hv : CompatibleEntries (gram v)) (hNo : NoCompatibleCollisions (gram v))
    (b : CutReal) (hb : CommonPairOverlap (by omega : 3≤n) v b) (hq : q<n.choose 2) :
    ∀ i j : PairIndex n, gram (indexedPairVectors (by omega : 3≤n) v) i j=
      (if i=j then 1 else 0)-natInverse (n.choose 2) := by
  have hn3 : 3≤n := by omega
  have hp : 0<(upperPairs n).length := by rw [upperPairs_length]; exact Nat.choose_pos (by omega)
  have hq' : q<(upperPairs n).length := by rwa [upperPairs_length]
  have hzero := row_sum_eq_zero_of_dimension_lt em hp (indexedPairVectors hn3 v) incidence
    (1-2*(b+natInverse (n.choose 2))) (b+natInverse (n.choose 2)) (-natInverse (n.choose 2))
    (2*((n-2 : ℕ) : CutReal)*(b+natInverse (n.choose 2)))
    (indexed_pair_structured hn3 v hv b hb)
    (four_leaf_lambda_positive em hn v hv hNo b hb)
    (overlap_shift_nonnegative em hn3 v hv b hb)
    (indexed_pair_row_sum hn3 v hv b hb) hq'
  have hpos : 0<2*(n-2) := by omega
  have hcast : ((2*(n-2) : ℕ) : CutReal)=2*((n-2 : ℕ) : CutReal) := by
    rw [Nat.cast_mul,Nat.cast_ofNat]
  have hdelta : b+natInverse (n.choose 2)=0 := by
    apply nat_left_cancel hpos
    rw [hcast,mul_zero]
    exact hzero
  intro i j
  rw [indexed_pair_structured hn3 v hv b hb]
  unfold structured
  rw [hdelta,mul_zero,sub_zero,one_mul,zero_mul,add_zero]
  rfl


end PHI1Paper.TreeOverlapTransitive
