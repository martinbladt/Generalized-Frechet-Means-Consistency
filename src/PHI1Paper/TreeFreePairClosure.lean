module

public import PHI1Paper.FreePairOrbitClosure
public import PHI1Paper.TreeGramStabilizers
public import PHI1Paper.ProperCompletionRank

@[expose] public section

/-! # Orbit closure for the actual unprescribed tree Gram entries -/

namespace PHI1Paper.TreeFreePairClosure

open PhiMeans.ChoiceFree PHI1ACFree
open MaskAlgebra MaskPermutations ClusterHeights SourceCentering
open PHI1Choice.FiniteGram PSDGram ProperTreeCoordinates ProperTreeSymmetry
open GeneralTreeGram TreeRayPoints ProjectiveGramClassification
open GeneralConeGram ConeAxis ConeGramClassification
open TreeEquivariantExistence FiniteOrthogonalCongruence FreePairOrbitClosure

local instance (priority := 3000) leafGroup (n : ℕ) : Group (Equiv.Perm (Fin n)) :=
  leafPermutationGroup n

instance clusterAction (n : ℕ) :
    MulAction (Equiv.Perm (Fin n)) (Fin (ProperClusterIndex.size n)) where
  smul σ i := indexPermutation σ i
  one_smul i := congrArg (fun e : Equiv.Perm (Fin (ProperClusterIndex.size n)) => e i)
    indexPermutation_identity
  mul_smul σ τ i := congrArg (fun e : Equiv.Perm (Fin (ProperClusterIndex.size n)) => e i)
    (indexPermutation_composition σ τ)

def Free {n : ℕ} (i j : Fin (ProperClusterIndex.size n)) : Prop :=
  ¬Compat (cluster i) (cluster j)

theorem compat_symmetric {n : ℕ} {A B : Mask n} (h : Compat A B) : Compat B A := by
  rcases h with h | h | h
  · exact Or.inl (fun i hi hj => h i hj hi)
  · exact Or.inr (Or.inr h)
  · exact Or.inr (Or.inl h)

theorem free_symmetric {n : ℕ} (i j : Fin (ProperClusterIndex.size n)) :
    Free i j ↔ Free j i :=
  ⟨fun h hc => h (compat_symmetric hc),fun h hc => h (compat_symmetric hc)⟩

theorem free_distinct {n : ℕ} {i j : Fin (ProperClusterIndex.size n)}
    (h : Free i j) : i≠j := by
  intro he
  subst j
  exact h (Or.inr (Or.inl (below_refl _)))

theorem compat_action_iff {n : ℕ} (σ : Equiv.Perm (Fin n))
    (i j : Fin (ProperClusterIndex.size n)) :
    Compat (cluster (σ•i)) (cluster (σ•j)) ↔ Compat (cluster i) (cluster j) := by
  change Compat (cluster (indexPermutation σ i)) (cluster (indexPermutation σ j)) ↔ _
  rw [cluster_indexPermutation,cluster_indexPermutation]
  constructor
  · intro h
    have hh := CanonicalTreeSymmetry.compat_relabel σ.symm h
    rwa [relabel_inverse,relabel_inverse] at hh
  · exact CanonicalTreeSymmetry.compat_relabel σ

theorem free_action_iff {n : ℕ} (σ : Equiv.Perm (Fin n))
    (i j : Fin (ProperClusterIndex.size n)) : Free (σ•i) (σ•j) ↔ Free i j :=
  not_congr (compat_action_iff σ i j)

def orbitClosure {n : ℕ} (H : Subgroup (Equiv.Perm (Fin n))) :
    Subgroup (Equiv.Perm (Fin n)) := closure (@Free n) free_action_iff H

theorem le_orbitClosure {n : ℕ} (H : Subgroup (Equiv.Perm (Fin n))) :
    H≤orbitClosure H := le_closure _ _ H

theorem orbitClosure_idempotent {n : ℕ} (H : Subgroup (Equiv.Perm (Fin n))) :
    orbitClosure (orbitClosure H)=orbitClosure H := closure_idempotent _ _ H

theorem orbitClosure_same_free_orbits {n : ℕ}
    (H : Subgroup (Equiv.Perm (Fin n))) {i j k l : Fin (ProperClusterIndex.size n)}
    (hij : Free i j) :
    SameOrbit (orbitClosure H) i j k l ↔ SameOrbit H i j k l :=
  sameOrbit_closure_iff _ _ H hij

theorem compatible_fixed (em : ∀ P : Prop, P ∨ ¬P) {n : ℕ}
    (M : ProperMatrix n) (hC : CompatibleEntries M)
    (i j : Fin (ProperClusterIndex.size n)) (h : ¬Free i j) :
    M i j=ProperCompletionRank.matrix n i j := by
  rcases em (Compat (cluster i) (cluster j)) with hc | hc
  · exact hC i j hc
  · exact False.elim (h hc)

theorem matrix_invariance_iff_orbitClosure
    (em : ∀ P : Prop, P ∨ ¬P) {n : ℕ} (M : ProperMatrix n)
    (hM : Symmetric M) (hC : CompatibleEntries M)
    (H : Subgroup (Equiv.Perm (Fin n))) :
    H≤TreeGramStabilizers.stabilizer M ↔ orbitClosure H≤TreeGramStabilizers.stabilizer M :=
  invariance_iff_closure em _ _ M (ProperCompletionRank.matrix n) H hM
    ProperCompletionRank.matrix_invariant (compatible_fixed em M hC)

theorem compatible_stabilizer_closed
    (em : ∀ P : Prop, P ∨ ¬P) {n : ℕ} (M : ProperMatrix n)
    (hM : Symmetric M) (hC : CompatibleEntries M) :
    orbitClosure (TreeGramStabilizers.stabilizer M)=TreeGramStabilizers.stabilizer M :=
  stabilizer_closed em _ _ M (ProperCompletionRank.matrix n) hM
    ProperCompletionRank.matrix_invariant (compatible_fixed em M hC)

theorem projective_realization_iff_orbitClosure
    (em : ∀ P : Prop, P ∨ ¬P) {n q : ℕ} (hn : 2≤n)
    (H : Subgroup (Equiv.Perm (Fin n))) (M : ProperMatrix n) :
    ProjectiveEquivariantRealization em hn H M q ↔
      ProjectiveEquivariantRealization em hn (orbitClosure H) M q := by
  rw [projective_equivariant_realization_iff,projective_equivariant_realization_iff]
  constructor
  · rintro ⟨hp,hr,hc,hnc,hi⟩
    have hh : H≤TreeGramStabilizers.stabilizer M := fun σ hσ => hi ⟨σ,hσ⟩
    have hh' := (matrix_invariance_iff_orbitClosure em M hp.1 hc H).mp hh
    exact ⟨hp,hr,hc,hnc,fun σ => hh' σ.property⟩
  · rintro ⟨hp,hr,hc,hnc,hi⟩
    exact ⟨hp,hr,hc,hnc,fun σ => hi ⟨σ.val,le_orbitClosure H σ.property⟩⟩

theorem cone_realization_iff_orbitClosure
    (em : ∀ P : Prop, P ∨ ¬P) {n q : ℕ} (hn : 2≤n)
    (H : Subgroup (Equiv.Perm (Fin n))) (M : ProperMatrix n) :
    ConeEquivariantRealization em hn H M q ↔
      ConeEquivariantRealization em hn (orbitClosure H) M q := by
  rw [cone_equivariant_realization_iff,cone_equivariant_realization_iff]
  constructor
  · rintro ⟨hp,hr,hc,hnc,hi⟩
    have hh : H≤TreeGramStabilizers.stabilizer M := fun σ hσ => hi ⟨σ,hσ⟩
    have hh' := (matrix_invariance_iff_orbitClosure em M hp.1 hc H).mp hh
    exact ⟨hp,hr,hc,hnc,fun σ => hh' σ.property⟩
  · rintro ⟨hp,hr,hc,hnc,hi⟩
    exact ⟨hp,hr,hc,hnc,fun σ => hi ⟨σ.val,le_orbitClosure H σ.property⟩⟩

theorem projective_feasibility_iff_orbitClosure
    (em : ∀ P : Prop, P ∨ ¬P) {n q : ℕ} (hn : 2≤n)
    (H : Subgroup (Equiv.Perm (Fin n))) :
    ProjectiveGroupFeasible em hn H q ↔ ProjectiveGroupFeasible em hn (orbitClosure H) q :=
  ⟨fun ⟨M,hM⟩ => ⟨M,(projective_realization_iff_orbitClosure em hn H M).mp hM⟩,
   fun ⟨M,hM⟩ => ⟨M,(projective_realization_iff_orbitClosure em hn H M).mpr hM⟩⟩

theorem cone_feasibility_iff_orbitClosure
    (em : ∀ P : Prop, P ∨ ¬P) {n q : ℕ} (hn : 2≤n)
    (H : Subgroup (Equiv.Perm (Fin n))) :
    ConeGroupFeasible em hn H q ↔ ConeGroupFeasible em hn (orbitClosure H) q :=
  ⟨fun ⟨M,hM⟩ => ⟨M,(cone_realization_iff_orbitClosure em hn H M).mp hM⟩,
   fun ⟨M,hM⟩ => ⟨M,(cone_realization_iff_orbitClosure em hn H M).mpr hM⟩⟩

end PHI1Paper.TreeFreePairClosure
