module

public import PHI1ACFree.Native.ChoiceFreePHI1TreeMatrixBridge
@[expose] public section

/-! # The genuine normalized pair clusters are the affine pair vertices

The pair normalization is obtained from the already proved actual cluster
sum. No supplied coordinate-normalization or vertex-correspondence assumption
is needed by the affine reconstruction theorem.
-/

namespace PhiMeans.ChoiceFree.TreeMatrixBridge

open TreeClusters TreeAffine TreeLeafAction TreeClusterGeometry

variable {n N : ℕ}

theorem included_indexedPairs_iff (pairs : Fin N ≃ LeafPair n) (i j : Fin N) :
    Included (pairs j).1 (pairs i).1 ↔ j=i := by
  constructor
  · intro h
    obtain ⟨a,b,hab,hj⟩ := exists_pairOfNe (pairs j)
    have ha : Member a (pairs j).1 := by
      rw [← hj]
      exact (member_pairOfNe a b hab a).mpr (.inl rfl)
    have hb : Member b (pairs j).1 := by
      rw [← hj]
      exact (member_pairOfNe a b hab b).mpr (.inr rfl)
    have hi := pairOfNe_eq a b hab (pairs i) (h a ha) (h b hb)
    exact pairs.injective (hj.symm.trans hi)
  · intro h
    subst j
    exact fun _ h => h

/-- The literal level of a normalized two-leaf cluster. -/
def normalizedPairScale (n : ℕ) : CutReal := reciprocalNat (n.choose 2-1)

theorem normalizedClusterCoordinates_indexedPair (pairs : Fin N ≃ LeafPair n)
    (i : Fin N) :
    normalizedClusterCoordinates pairs (pairs i).1=pairVertex (normalizedPairScale n) i := by
  funext j
  unfold normalizedClusterCoordinates clusterCoordinates
  rw [(pairs i).2]
  unfold normalizedPairScale pairVertex
  rw [show (2 : ℕ).choose 2=1 from rfl]
  by_cases h : j=i
  · rw [if_pos ((included_indexedPairs_iff pairs i j).mpr h),if_pos h,sub_self]
  · rw [if_neg (fun hc => h ((included_indexedPairs_iff pairs i j).mp hc)),
      if_neg h,sub_zero]

theorem normalizedPairScale_inverse [NeZero N] (hn : 3 ≤ n)
    (pairs : Fin N ≃ LeafPair n) :
    ((N : CutReal)-1)*normalizedPairScale n=1 := by
  have h := normalizedClusterCoordinates_sum pairs (indexedPair_isCl hn pairs (0 : Fin N))
  rw [normalizedClusterCoordinates_indexedPair,pairVertex_sum] at h
  exact h

/-- Exact equality in the existing affine sum-one hyperplane. -/
theorem normalizedClusterPoint_indexedPair [NeZero N] (hn : 3 ≤ n)
    (pairs : Fin N ≃ LeafPair n) (i : Fin N) :
    normalizedClusterPoint pairs (indexedPair_isCl hn pairs i)=
      sliceVertex (normalizedPairScale n) (normalizedPairScale_inverse hn pairs) i := by
  apply Subtype.ext
  exact normalizedClusterCoordinates_indexedPair pairs i

end PhiMeans.ChoiceFree.TreeMatrixBridge
