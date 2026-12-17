module

public import PHI1Paper.Native.ChoiceFreePHI1TreeFiniteWitnesses
public import PHI1ACFree.Native.ChoiceFreePHI1TreeCellAction
public import PHI1Paper.Native.ChoiceFreePHI1TreeClusterIncidence
public import PHI1Paper.Native.ChoiceFreePHI1TreePairVertices
public import PHI1Paper.Native.ChoiceFreePHI1TreeClusterEquivariance
public import PHI1ACFree.Native.ChoiceFreePHI1TreeCellRelabeling
@[expose] public section

/-! # Leaf relabeling from actual affine cellularity

The cluster action, its cardinality preservation and its Euclidean distance
preservation are all derived from the given affine map.  The only simultaneous
witness assembly uses an explicit Boolean enumeration of the finite leaf subsets.
The cells are the explicit full nonnegative hierarchy cells of this development.
-/

namespace PhiMeans.ChoiceFree.TreeCellClassification

open TreeClusters TreeAffine TreeLeafAction TreeClusterGeometry
  TreeMatrixBridge TreeCellAction TreeFiniteWitnesses TreeConeAction TreeCellRelabeling

variable {n N : ℕ} [NeZero N]

/-- Finite witness assembly produces the actual image-cluster map. -/
theorem exists_cellular_cluster_action (pairs : Fin N ≃ LeafPair n) (hn : 2 ≤ n)
    (T : Slice C N →ᵃ[C] Slice C N) (hinj : Function.Injective T)
    (hcell : PreservesCells pairs T) :
    ∃ π : Finset (Fin n) → Finset (Fin n),
      ∀ A, ∀ hA : IsCl A, ∃ hB : IsCl (π A),
        T (normalizedClusterPoint pairs hA)=normalizedClusterPoint pairs hB := by
  let P (A B : Finset (Fin n)) : Prop :=
    ∀ hA : IsCl A, ∃ hB : IsCl B,
      T (normalizedClusterPoint pairs hA)=normalizedClusterPoint pairs hB
  apply finiteSubsetWitnesses (∅ : Finset (Fin n)) P
  intro A
  letI : Decidable (IsCl A) := inferInstanceAs (Decidable (2 ≤ A.card ∧ A.card<n))
  by_cases hA : IsCl A
  · obtain ⟨B,hB,hT⟩ := cellular_maps_cluster pairs hn T hinj hcell hA
    exact ⟨B,fun _ => ⟨hB,hT⟩⟩
  · exact ⟨∅,fun h => (hA h).elim⟩

private theorem clusterPoint_injective (pairs : Fin N ≃ LeafPair n)
    {A B : Finset (Fin n)} (hA : IsCl A) (hB : IsCl B)
    (h : normalizedClusterPoint pairs hA=normalizedClusterPoint pairs hB) : A=B := by
  apply normalizedCluster_injective hA hB
  have he := congrArg (matrixPoint pairs) h
  rw [matrixPoint_cluster,matrixPoint_cluster] at he
  exact he

/-- Every affine injection preserving the full cells and their Euclidean
quadratic metric is an actual permutation of leaf-pair coordinates. -/
theorem cellular_is_leafAffine (pairs : Fin N ≃ LeafPair n) (hn : 3 ≤ n)
    (T : Slice C N →ᵃ[C] Slice C N) (hinj : Function.Injective T)
    (hcell : PreservesCells pairs T) (hmetric : PreservesSquaredDistance T) :
    ∃ σ : Equiv.Perm (Fin n), T=leafAffine pairs σ := by
  have hn₂ : 2 ≤ n := Nat.le_trans (by decide : 2 ≤ 3) hn
  obtain ⟨π,hπ⟩ := exists_cellular_cluster_action pairs hn₂ T hinj hcell
  have hcl (A : Finset (Fin n)) (hA : IsCl A) : IsCl (π A) := by
    obtain ⟨hB,_⟩ := hπ A hA
    exact hB
  have hpoint (A : Finset (Fin n)) (hA : IsCl A) :
      T (normalizedClusterPoint pairs hA)=normalizedClusterPoint pairs (hcl A hA) := by
    obtain ⟨hB,hT⟩ := hπ A hA
    exact hT
  have hcard (A : Finset (Fin n)) (hA : IsCl A) : (π A).card=A.card :=
    (cellular_cluster_cardinality pairs hn₂ T hcell hmetric hA (hcl A hA) (hpoint A hA)).symm
  have hπinj (A B : Finset (Fin n)) (hA : IsCl A) (hB : IsCl B)
      (he : π A=π B) : A=B := by
    apply clusterPoint_injective pairs hA hB
    apply hinj
    rw [hpoint A hA,hpoint B hB]
    apply Subtype.ext
    exact congrArg (normalizedClusterCoordinates pairs) he
  have hdist (A B : Finset (Fin n)) (hA : IsCl A) (hB : IsCl B) :
      matrixSquaredDistance (normalizedCluster (π A)) (normalizedCluster (π B))=
        matrixSquaredDistance (normalizedCluster A) (normalizedCluster B) := by
    have h := congrArg (fun r : C => 2*r)
      (hmetric (normalizedClusterPoint pairs hA) (normalizedClusterPoint pairs hB))
    rw [hpoint A hA,hpoint B hB] at h
    rw [← matrixOfCoordinates_squaredDistance,← matrixOfCoordinates_squaredDistance] at h
    change matrixSquaredDistance (matrixPoint pairs (normalizedClusterPoint pairs (hcl A hA)))
        (matrixPoint pairs (normalizedClusterPoint pairs (hcl B hB)))=
      matrixSquaredDistance (matrixPoint pairs (normalizedClusterPoint pairs hA))
        (matrixPoint pairs (normalizedClusterPoint pairs hB)) at h
    rw [matrixPoint_cluster,matrixPoint_cluster,matrixPoint_cluster,matrixPoint_cluster] at h
    exact h
  obtain ⟨σ,hσ,_⟩ := clusterRelabeling_of_squaredDistances hn π hcl hcard hπinj hdist
  refine ⟨σ,?_⟩
  apply affineMaps_ext_pairVertices (normalizedPairScale n) (normalizedPairScale_inverse hn pairs)
  intro i
  let j := leafCoordinatePermutation pairs σ i
  have hA := indexedPair_isCl hn pairs i
  have hB := indexedPair_isCl hn pairs j
  have he : π (pairs i).1=(pairs j).1 :=
    (hσ _ hA).trans (leafCoordinatePermutation_pair pairs σ i).symm
  have hp : normalizedClusterPoint pairs (hcl (pairs i).1 hA)=
      normalizedClusterPoint pairs hB := by
    apply Subtype.ext
    exact congrArg (normalizedClusterCoordinates pairs) he
  calc
    T (sliceVertex (normalizedPairScale n) (normalizedPairScale_inverse hn pairs) i) =
        T (normalizedClusterPoint pairs hA) :=
      congrArg T (normalizedClusterPoint_indexedPair hn pairs i).symm
    _ = normalizedClusterPoint pairs (hcl (pairs i).1 hA) := hpoint _ hA
    _ = normalizedClusterPoint pairs hB := hp
    _ = sliceVertex (normalizedPairScale n) (normalizedPairScale_inverse hn pairs) j :=
      normalizedClusterPoint_indexedPair hn pairs j
    _ = leafAffine (K := C) pairs σ (sliceVertex (normalizedPairScale n)
        (normalizedPairScale_inverse hn pairs) i) :=
      (leafAffine_pairVertex pairs σ (normalizedPairScale n) (normalizedPairScale_inverse hn pairs) i).symm

/-- The explicit leaf action is faithful, tested on the actual cluster points. -/
theorem leafAffine_faithful (pairs : Fin N ≃ LeafPair n) (hn : 3 ≤ n)
    {σ τ : Equiv.Perm (Fin n)}
    (h : leafAffine (K := C) pairs σ=leafAffine pairs τ) : σ=τ := by
  apply relabeling_unique hn (fun A => A.map σ.toEmbedding) σ τ
  · intro _ _
    rfl
  · intro A hA
    have he := congrArg (fun U : Slice C N →ᵃ[C] Slice C N =>
      U (normalizedClusterPoint pairs hA)) h
    rw [leafAffine_normalizedClusterPoint,leafAffine_normalizedClusterPoint] at he
    exact clusterPoint_injective pairs (native_map_isCl σ hA) (native_map_isCl τ hA) he

/-- Exact uniqueness of the inducing leaf relabeling. -/
theorem cellular_is_unique_leafAffine (pairs : Fin N ≃ LeafPair n) (hn : 3 ≤ n)
    (T : Slice C N →ᵃ[C] Slice C N) (hinj : Function.Injective T)
    (hcell : PreservesCells pairs T) (hmetric : PreservesSquaredDistance T) :
    ∃! σ : Equiv.Perm (Fin n), T=leafAffine pairs σ := by
  obtain ⟨σ,hσ⟩ := cellular_is_leafAffine pairs hn T hinj hcell hmetric
  refine ⟨σ,hσ,?_⟩
  intro τ hτ
  exact leafAffine_faithful pairs hn (hτ.symm.trans hσ)

/-- The cellular Euclidean affine maps are exactly the faithful natural
leaf action; the converse verifies actual cell and metric preservation. -/
theorem cellular_iff_unique_leafAffine (pairs : Fin N ≃ LeafPair n) (hn : 3 ≤ n)
    (T : Slice C N →ᵃ[C] Slice C N) :
    (Function.Injective T ∧ PreservesCells pairs T ∧ PreservesSquaredDistance T) ↔
      ∃! σ : Equiv.Perm (Fin n), T=leafAffine pairs σ := by
  constructor
  · rintro ⟨hinj,hcell,hmetric⟩
    exact cellular_is_unique_leafAffine pairs hn T hinj hcell hmetric
  · rintro ⟨σ,rfl,_⟩
    exact ⟨(leafEquiv (K := C) pairs σ).injective,
      leafAffine_preserves_cells pairs σ,leafAffine_preserves_squaredDistance pairs σ⟩

theorem leafLinear_faithful (pairs : Fin N ≃ LeafPair n) (hn : 3 ≤ n)
    {σ τ : Equiv.Perm (Fin n)} (h : leafLinear pairs σ=leafLinear pairs τ) : σ=τ := by
  apply leafAffine_faithful pairs hn
  apply AffineMap.ext
  intro x
  apply Subtype.ext
  exact congrArg (fun L : (Fin N → C) →ₗ[C] (Fin N → C) => L x.1) h

/-- An orthogonal map preserving the actual full cones is the unique
leaf-coordinate permutation, on the whole ambient vector space. -/
theorem conical_is_unique_leafLinear (pairs : Fin N ≃ LeafPair n) (hn : 3 ≤ n)
    (L : (Fin N → C) →ₗ[C] (Fin N → C)) (horth : Orthogonal L)
    (hcone : PreservesCones pairs L) :
    ∃! σ : Equiv.Perm (Fin n), L=leafLinear pairs σ := by
  have hn₂ : 2 ≤ n := Nat.le_trans (by decide : 2 ≤ 3) hn
  let hsum := conical_preserves_sum pairs hn₂ L horth hcone
  obtain ⟨σ,hσ,_⟩ := cellular_is_unique_leafAffine pairs hn (sliceRestriction L hsum)
    (sliceRestriction_injective L hsum horth)
    (sliceRestriction_preserves_cells pairs L hsum hcone)
    (sliceRestriction_preserves_squaredDistance L hsum horth)
  have hL : L=leafLinear pairs σ := by
    apply linearMaps_ext_slice
    intro x
    exact congrArg Subtype.val (congrArg (fun U : Slice C N →ᵃ[C] Slice C N => U x) hσ)
  refine ⟨σ,hL,?_⟩
  intro τ hτ
  exact leafLinear_faithful pairs hn (hτ.symm.trans hL)

/-- The orthogonal conical maps are exactly the same faithful leaf action. -/
theorem conical_iff_unique_leafLinear (pairs : Fin N ≃ LeafPair n) (hn : 3 ≤ n)
    (L : (Fin N → C) →ₗ[C] (Fin N → C)) :
    (Orthogonal L ∧ PreservesCones pairs L) ↔
      ∃! σ : Equiv.Perm (Fin n), L=leafLinear pairs σ := by
  constructor
  · rintro ⟨horth,hcone⟩
    exact conical_is_unique_leafLinear pairs hn L horth hcone
  · rintro ⟨σ,rfl,_⟩
    exact ⟨leafLinear_orthogonal pairs σ,leafLinear_preserves_cones pairs σ⟩

end PhiMeans.ChoiceFree.TreeCellClassification
