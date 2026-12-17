module

public import PHI1Paper.FiniteGramStabilizer
public import PHI1Paper.TreeComplementRepresentations

@[expose] public section

/-! # Exact leaf-symmetry groups of actual tree maps and their conjugacy

The group is defined directly on the native leaf-permutation group.
Its action on the actual proper-cluster index is explicit, and source
relabelling conjugates this subgroup for the literal ray Gram matrices.
-/
namespace PHI1Paper.TreeGramStabilizers

open PhiMeans.ChoiceFree PHI1ACFree PHI1Choice.FiniteGram
open SourceCentering SourceConeMetric
open ProperTreeSymmetry GeneralTreeGram TreeRayPoints ProjectiveGramClassification
open GeneralConeGram ConeAxis ConeGramClassification
open FiniteOrthogonalCongruence ProjectiveAmbientClassification ConeAmbientClassification
open TreeEquivariantExistence

local instance (priority := 3000) leafGroup (n : ℕ) : Group (Equiv.Perm (Fin n)) :=
  leafPermutationGroup n

private instance leafClusterAction (n : ℕ) :
    MulAction (Equiv.Perm (Fin n)) (Fin (ProperClusterIndex.size n)) where
  smul σ i := indexPermutation σ i
  one_smul i := congrArg (fun e : Equiv.Perm (Fin (ProperClusterIndex.size n)) => e i)
    indexPermutation_identity
  mul_smul σ τ i := congrArg (fun e : Equiv.Perm (Fin (ProperClusterIndex.size n)) => e i)
    (indexPermutation_composition σ τ)

/-- The actual subgroup of leaf permutations preserving the indexed Gram matrix. -/
def stabilizer {n : ℕ} (M : ProperMatrix n) : Subgroup (Equiv.Perm (Fin n)) :=
  FiniteGramStabilizer.stabilizer M

def relabelMatrix {n : ℕ} (M : ProperMatrix n) (h : Equiv.Perm (Fin n)) : ProperMatrix n :=
  FiniteGramStabilizer.relabel M h

theorem mem_stabilizer_iff {n : ℕ} (M : ProperMatrix n) (σ : Equiv.Perm (Fin n)) :
    σ∈stabilizer M ↔ PSDPermutations.Invariant M (indexPermutation σ) := Iff.rfl

theorem mem_relabel_stabilizer_iff {n : ℕ} (M : ProperMatrix n)
    (h g : Equiv.Perm (Fin n)) :
    g∈stabilizer (relabelMatrix M h) ↔ h⁻¹*g*h∈stabilizer M :=
  FiniteGramStabilizer.mem_relabel_stabilizer_iff M h g

/-- The subgroup is exactly the set of leaf permutations admitting an ambient orthogonal implementation. -/
theorem projective_mem_stabilizer_iff_available
    (em : ∀ P : Prop, P ∨ ¬P) {n q : ℕ} (hn : 2≤n)
    (f : ProjectiveTree n → Coordinates q) (hf : PreservesFullCells f)
    (hs : f (star em hn)=0) (σ : Equiv.Perm (Fin n)) :
    σ∈stabilizer (gram (rayImages em hn f)) ↔
    ∃ T : Coordinates q ≃ₗ[CutReal] Coordinates q,
      PreservesPairing T ∧ ∀ x, T (f x)=f (NormalizedTreeSymmetry.projectiveRelabel σ x) :=
  (projective_ambient_leaf_equivariance_iff em hn f hf hs σ).symm

theorem cone_mem_stabilizer_iff_available
    (em : ∀ P : Prop, P ∨ ¬P) {n q : ℕ} (hn : 2≤n)
    (J : ConeTree n → Coordinates q) (hJ : PreservesFullConeCells J)
    (hJ0 : J (origin n)=0) (σ : Equiv.Perm (Fin n)) :
    σ∈stabilizer (gram (coneRayImages em hn J)) ↔
    ∃ T : Coordinates q ≃ₗ[CutReal] Coordinates q,
      PreservesPairing T ∧ ∀ x, T (J x)=J (coneRelabel σ x) :=
  (cone_ambient_leaf_equivariance_iff em hn J hJ hJ0 σ).symm

def relabelProjectiveMap {n q : ℕ} (f : ProjectiveTree n → Coordinates q)
    (h : Equiv.Perm (Fin n)) : ProjectiveTree n → Coordinates q :=
  fun x => f (NormalizedTreeSymmetry.projectiveRelabel h.symm x)

def relabelConeMap {n q : ℕ} (J : ConeTree n → Coordinates q)
    (h : Equiv.Perm (Fin n)) : ConeTree n → Coordinates q := fun x => J (coneRelabel h.symm x)

theorem projective_relabel_ray_gram
    (em : ∀ P : Prop, P ∨ ¬P) {n q : ℕ} (hn : 2≤n)
    (f : ProjectiveTree n → Coordinates q) (h : Equiv.Perm (Fin n)) :
    gram (rayImages em hn (relabelProjectiveMap f h))=
      relabelMatrix (gram (rayImages em hn f)) h := by
  funext i j
  change dot (f (NormalizedTreeSymmetry.projectiveRelabel h.symm (clusterPoint em hn i)))
      (f (NormalizedTreeSymmetry.projectiveRelabel h.symm (clusterPoint em hn j)))=
    dot (f (clusterPoint em hn (indexPermutation h.symm i)))
      (f (clusterPoint em hn (indexPermutation h.symm j)))
  rw [relabel_clusterPoint em hn,relabel_clusterPoint em hn]

theorem cone_relabel_ray_gram
    (em : ∀ P : Prop, P ∨ ¬P) {n q : ℕ} (hn : 2≤n)
    (J : ConeTree n → Coordinates q) (h : Equiv.Perm (Fin n)) :
    gram (coneRayImages em hn (relabelConeMap J h))=
      relabelMatrix (gram (coneRayImages em hn J)) h := by
  have hfamily : coneRayImages em hn (relabelConeMap J h)=
      fun i => coneRayImages em hn J (indexPermutation h.symm i) := by
    funext i
    change J (includeProjective (NormalizedTreeSymmetry.projectiveRelabel h.symm (clusterPoint em hn i)))-
      J (includeProjective (NormalizedTreeSymmetry.projectiveRelabel h.symm (star em hn)))=_
    rw [relabel_clusterPoint em hn,projectiveRelabel_star em hn]
    rfl
  rw [hfamily]
  rfl

/-- Literal source relabelling conjugates the available leaf group. -/
theorem projective_relabel_group_conjugacy
    (em : ∀ P : Prop, P ∨ ¬P) {n q : ℕ} (hn : 2≤n)
    (f : ProjectiveTree n → Coordinates q) (h g : Equiv.Perm (Fin n)) :
    g∈stabilizer (gram (rayImages em hn (relabelProjectiveMap f h))) ↔
      h⁻¹*g*h∈stabilizer (gram (rayImages em hn f)) := by
  rw [projective_relabel_ray_gram em hn]
  exact mem_relabel_stabilizer_iff _ h g

theorem cone_relabel_group_conjugacy
    (em : ∀ P : Prop, P ∨ ¬P) {n q : ℕ} (hn : 2≤n)
    (J : ConeTree n → Coordinates q) (h g : Equiv.Perm (Fin n)) :
    g∈stabilizer (gram (coneRayImages em hn (relabelConeMap J h))) ↔
      h⁻¹*g*h∈stabilizer (gram (coneRayImages em hn J)) := by
  rw [cone_relabel_ray_gram em hn]
  exact mem_relabel_stabilizer_iff _ h g

end PHI1Paper.TreeGramStabilizers
