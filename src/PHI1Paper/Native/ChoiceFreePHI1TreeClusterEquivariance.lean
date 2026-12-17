module

public import PHI1ACFree.Native.ChoiceFreePHI1TreeMatrixBridge
@[expose] public section

/-! # Leaf relabelings act on the actual normalized cluster points -/

namespace PhiMeans.ChoiceFree.TreeMatrixBridge

open TreeClusters TreeAffine TreeLeafAction TreeClusterGeometry

variable {n N : ℕ}

private theorem member_map_equiv (σ : Equiv.Perm (Fin n))
    (A : Finset (Fin n)) (j : Fin n) :
    Member j (A.map σ.toEmbedding) ↔ Member (σ.symm j) A := by
  constructor
  · intro h
    obtain ⟨i,hi,he⟩ := Multiset.mem_map.mp h
    change σ i=j at he
    rw [← he,Equiv.symm_apply_apply]
    exact hi
  · intro h
    exact Multiset.mem_map.mpr ⟨σ.symm j,h,σ.apply_symm_apply j⟩

theorem included_map_iff (σ : Equiv.Perm (Fin n)) (A B : Finset (Fin n)) :
    Included (A.map σ.toEmbedding) (B.map σ.toEmbedding) ↔ Included A B := by
  constructor
  · intro h i hi
    have ha : Member (σ i) (A.map σ.toEmbedding) :=
      (member_map_equiv σ A (σ i)).mpr ((σ.symm_apply_apply i).symm ▸ hi)
    have hb := (member_map_equiv σ B (σ i)).mp (h (σ i) ha)
    rw [Equiv.symm_apply_apply] at hb
    exact hb
  · intro h i hi
    exact (member_map_equiv σ B i).mpr (h (σ.symm i) ((member_map_equiv σ A i).mp hi))

theorem native_map_isCl (σ : Equiv.Perm (Fin n))
    {A : Finset (Fin n)} (hA : IsCl A) : IsCl (A.map σ.toEmbedding) := by
  change 2 ≤ (A.map σ.toEmbedding).card ∧ (A.map σ.toEmbedding).card<n
  rw [native_map_card]
  exact hA

/-- Coordinate permutations send literal cluster coordinates to the relabeled
cluster, including the actual normalization factor. -/
theorem coordinateLinear_normalizedCluster (pairs : Fin N ≃ LeafPair n)
    (σ : Equiv.Perm (Fin n)) (A : Finset (Fin n)) :
    coordinateLinear (leafCoordinatePermutation pairs σ) (normalizedClusterCoordinates pairs A)=
      normalizedClusterCoordinates pairs (A.map σ.toEmbedding) := by
  funext k
  let e := leafCoordinatePermutation pairs σ
  have hp : (pairs (e.symm k)).1.map σ.toEmbedding=(pairs k).1 := by
    have h := leafCoordinatePermutation_pair pairs σ (e.symm k)
    change (pairs (e (e.symm k))).1=(pairs (e.symm k)).1.map σ.toEmbedding at h
    rw [Equiv.apply_symm_apply] at h
    exact h.symm
  have hi := included_map_iff σ (pairs (e.symm k)).1 A
  rw [hp] at hi
  change normalizedClusterCoordinates pairs A (e.symm k)=
    normalizedClusterCoordinates pairs (A.map σ.toEmbedding) k
  unfold normalizedClusterCoordinates clusterCoordinates
  rw [native_map_card]
  split
  · rename_i hp
    exact (if_pos (hi.mpr hp)).symm
  · rename_i hp
    exact (if_neg (fun hq => hp (hi.mp hq))).symm

/-- Equivariance as equality of points of the actual affine hyperplane. -/
theorem leafAffine_normalizedClusterPoint [NeZero N] (pairs : Fin N ≃ LeafPair n)
    (σ : Equiv.Perm (Fin n)) {A : Finset (Fin n)} (hA : IsCl A) :
    leafAffine (K := CutReal) pairs σ (normalizedClusterPoint pairs hA)=
      normalizedClusterPoint pairs (native_map_isCl σ hA) := by
  apply Subtype.ext
  exact coordinateLinear_normalizedCluster pairs σ A

end PhiMeans.ChoiceFree.TreeMatrixBridge
