module

public import PHI1Paper.TreeRayPoints

@[expose] public section

/-! # Literal normalized matrices for the canonical landmarks

The star and proper-cluster landmarks used by the all-target classification
are exactly the equidistant and normalized cluster matrices in the article
and in the native hierarchy-cell geometry. No real-number transport or
choice of a representative is needed for these identifications.
-/

namespace PHI1Paper.TreeRayCoordinateBridge

open PhiMeans.ChoiceFree PHI1ACFree
open MaskAlgebra ClusterHeights SourceCentering NormalizedCompletion
open ProperTreeCoordinates ProjectiveCoefficientRealization TreeRayPoints
open PHI1Equivariance.PermutationRepresentation

private instance maskDecision (n : ℕ) : DecidableEq (Mask n) :=
  MaskPermutations.maskDecidableEq n

private instance memberDecision {n : ℕ} (a : Fin n) (A : Mask n) :
    Decidable (Member a A) := inferInstanceAs (Decidable (bit A a=true))

private instance nativeMemberDecision {n : ℕ} (a : Fin n) (A : Finset (Fin n)) :
    Decidable (TreeClusters.Member a A) := inferInstanceAs (Decidable (a ∈ A.val))

theorem heightDrops_zero (n : ℕ) :
    heightDrops (0 : Fin (ProperClusterIndex.size n) → CutReal)=0 := by
  funext A
  by_cases hA : Proper A
  · rw [heightDrops,dif_pos hA]
    exact zero_mul _
  · exact heightDrops_improper _ hA

theorem heightDrops_unit {n : ℕ} (i : Fin (ProperClusterIndex.size n)) (A : Mask n) :
    heightDrops (unitCoefficient (K := CutReal) i) A=
      if A=cluster i then natInverse (denominator (cluster i)) else 0 := by
  by_cases hAi : A=cluster i
  · subst A
    rw [heightDrops_cluster,unitCoefficient,if_pos rfl,one_mul,if_pos rfl]
  · rw [if_neg hAi]
    by_cases hA : Proper A
    · have hindex : clusterIndex A hA≠i := by
        intro he
        apply hAi
        exact (cluster_clusterIndex A hA).symm.trans (congrArg cluster he)
      rw [heightDrops,dif_pos hA,unitCoefficient,if_neg hindex,zero_mul]
    · exact heightDrops_improper _ hA

theorem weighted_heightDrops_unit {n : ℕ}
    (i : Fin (ProperClusterIndex.size n)) (w : Mask n → CutReal) :
    sum (fun A => w A*heightDrops (unitCoefficient i) A)=
      w (cluster i)*natInverse (denominator (cluster i)) := by
  calc
    _ = sum (fun A => if A=cluster i then
        w (cluster i)*natInverse (denominator (cluster i)) else 0) := by
      apply congrArg sum
      funext A
      rw [heightDrops_unit]
      by_cases hA : A=cluster i
      · subst A
        rw [if_pos rfl,if_pos rfl]
      · rw [if_neg hA,if_neg hA,mul_zero]
    _ = _ := MaskPermutations.sum_single _ _

theorem pairSum_heightDrops_unit {n : ℕ}
    (i : Fin (ProperClusterIndex.size n)) (a b : Fin n) :
    pairSum (heightDrops (unitCoefficient i)) a b=
      if Member a (cluster i) ∧ Member b (cluster i)
        then natInverse (denominator (cluster i)) else 0 := by
  unfold pairSum
  calc
    _ = sum (fun A => if A=cluster i then
        (if Member a (cluster i) ∧ Member b (cluster i)
          then natInverse (denominator (cluster i)) else 0) else 0) := by
      apply congrArg sum
      funext A
      rw [heightDrops_unit]
      by_cases hA : A=cluster i
      · subst A
        rw [if_pos rfl,if_pos rfl]
        by_cases hab : Member a (cluster i) ∧ Member b (cluster i)
        · rw [if_pos hab,if_pos hab]
        · rw [if_neg hab,if_neg hab]
      · rw [if_neg hA,if_neg hA]
        exact ite_self _
    _ = _ := MaskPermutations.sum_single _ _

theorem unit_root_height {n : ℕ} (hn : 2 ≤ n)
    (i : Fin (ProperClusterIndex.size n)) :
    natInverse (n.choose 2)*
      (1+sum (fun A => ((card A).choose 2 : CutReal)*heightDrops (unitCoefficient i) A))=
        natInverse (denominator (cluster i)) := by
  rw [weighted_heightDrops_unit]
  have hD := natInverse_cancel (denominator_positive (cluster_proper i))
  have hN := natInverse_cancel (Nat.choose_pos hn)
  have hnat : denominator (cluster i)+(card (cluster i)).choose 2=n.choose 2 :=
    Nat.sub_add_cancel (choose_two_strict (cluster_proper i).1 (cluster_proper i).2).le
  have hcast : (denominator (cluster i) : CutReal)+((card (cluster i)).choose 2 : CutReal)=
      (n.choose 2 : CutReal) := by rw [← Nat.cast_add,hnat]
  calc
    _ = natInverse (n.choose 2)*
        (((denominator (cluster i) : CutReal)+((card (cluster i)).choose 2 : CutReal))*
          natInverse (denominator (cluster i))) := by rw [add_mul,hD]
    _ = natInverse (denominator (cluster i)) := by
      rw [hcast,← mul_assoc,mul_comm (natInverse (n.choose 2)),hN,one_mul]

theorem star_matrix (em : ∀ P : Prop, P ∨ ¬P) {n : ℕ} (hn : 2 ≤ n) :
    (star em hn).val=equi (natInverse (n.choose 2)) := by
  change smallCoefficientMatrix (0 : Fin (ProperClusterIndex.size n) → CutReal)=_
  unfold smallCoefficientMatrix
  rw [heightDrops_zero]
  have hz : (fun A : Mask n => ((card A).choose 2 : CutReal)*(0 : Mask n → CutReal) A)=
      (fun _ => 0) := by funext A; exact mul_zero _
  rw [hz,sum_zero,add_zero,mul_one]
  funext a b
  unfold coefficientPoint equi pairSum
  simp only [Pi.zero_apply,ite_self,sum_zero,sub_zero]

theorem clusterPoint_matrix_entry (em : ∀ P : Prop, P ∨ ¬P) {n : ℕ} (hn : 2 ≤ n)
    (i : Fin (ProperClusterIndex.size n)) (a b : Fin n) :
    (clusterPoint em hn i).val a b=
      if a=b then 0 else if Member a (cluster i) ∧ Member b (cluster i)
        then 0 else natInverse (denominator (cluster i)) := by
  change smallCoefficientMatrix (unitCoefficient i) a b=_
  rw [smallCoefficientMatrix,unit_root_height hn,coefficientPoint,pairSum_heightDrops_unit]
  by_cases hab : a=b
  · rw [if_pos hab,if_pos hab]
  · rw [if_neg hab,if_neg hab]
    by_cases h : Member a (cluster i) ∧ Member b (cluster i)
    · rw [if_pos h,if_pos h,sub_self]
    · rw [if_neg h,if_neg h,sub_zero]

theorem natInverse_eq_native_reciprocal {m : ℕ} (hm : 0 < m) :
    natInverse m=TreeClusterGeometry.reciprocalNat m := by
  apply nat_left_cancel hm
  rw [natInverse_cancel hm,TreeClusterGeometry.reciprocalNat_inverse m hm]

theorem star_eq_native_normalizedEquidistant
    (em : ∀ P : Prop, P ∨ ¬P) {n : ℕ} (hn : 2 ≤ n) :
    (star em hn).val=TreeClusterGeometry.normalizedEquidistant n := by
  rw [star_matrix,natInverse_eq_native_reciprocal (Nat.choose_pos hn)]
  rfl

theorem clusterPoint_eq_native_normalizedCluster
    (em : ∀ P : Prop, P ∨ ¬P) {n : ℕ} (hn : 2 ≤ n)
    (A : Finset (Fin n)) (hA : TreeClusters.IsCl A) :
    (clusterPoint em hn (clusterIndex (SourceCellBridge.clusterMask A)
      (SourceCellBridge.proper_clusterMask hA))).val=TreeClusterGeometry.normalizedCluster A := by
  funext a b
  rw [clusterPoint_matrix_entry,cluster_clusterIndex]
  have hden : denominator (SourceCellBridge.clusterMask A)=n.choose 2-A.card.choose 2 := by
    rw [denominator,SourceCellBridge.card_clusterMask]
  rw [natInverse_eq_native_reciprocal
    (denominator_positive (SourceCellBridge.proper_clusterMask hA)),hden]
  change (if a=b then 0 else if Member a (SourceCellBridge.clusterMask A) ∧
    Member b (SourceCellBridge.clusterMask A) then 0 else _) =
    (if a=b then 0 else if TreeClusters.Member a A ∧ TreeClusters.Member b A then 0 else _)
  simp only [SourceCellBridge.member_clusterMask]

end PHI1Paper.TreeRayCoordinateBridge
