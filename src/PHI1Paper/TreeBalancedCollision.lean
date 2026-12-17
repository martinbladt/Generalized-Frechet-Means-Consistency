module

public import PHI1Paper.TreePairGramSource

@[expose] public section

/-! # The balanced four-leaf collision obstruction

The two compatible coefficient sums (ab)+(cd) and (ac)+(bd) are distinct
on the actual proper-cluster index. Their images cannot agree in any
injective full-cell realization. Together with the explicit four-vector
Gram identity this makes the balanced pair eigenvalue strictly positive.
-/

namespace PHI1Paper.TreeBalancedCollision

open PhiMeans.ChoiceFree PHI1ACFree
open MaskAlgebra ClusterHeights SourceCentering NormalizedCompletion
open PHI1Choice.FiniteGram PHI1Equivariance.PermutationRepresentation PSDGram
open ProperTreeCoordinates GeneralTreeGram TreePairOrbits TreePairGramSource
open MaximalHierarchyCriterion FiniteOrthogonalCongruence ConeAxis

local instance : IsOrderedRing CutReal := CutScalars.orderedRing

theorem pairIndex_comm {n : ℕ} (hn : 3≤n) (a b : Fin n) (hab : a≠b) :
    pairIndex hn a b hab=pairIndex hn b a (Ne.symm hab) := by
  apply ProperTreeSymmetry.cluster_injective
  rw [cluster_pairIndex,cluster_pairIndex,pairMask_comm]

theorem pairVector_comm {n q : ℕ} (hn : 3≤n)
    (v : Fin (ProperClusterIndex.size n) → Fin q → CutReal)
    (a b : Fin n) (hab : a≠b) :
    pairVector hn v a b hab=pairVector hn v b a (Ne.symm hab) := by
  unfold pairVector
  rw [pairIndex_comm hn a b hab]

theorem pairIndex_ne_of_missing {n : ℕ} (hn : 3≤n)
    (a b c d x : Fin n) (hab : a≠b) (hcd : c≠d)
    (hx : x=a ∨ x=b) (hxc : x≠c) (hxd : x≠d) :
    pairIndex hn a b hab≠pairIndex hn c d hcd := by
  intro he
  have hm := congrArg cluster he
  rw [cluster_pairIndex,cluster_pairIndex] at hm
  have hxA : Member x (pairMask a b) := (member_pairMask_iff a b x).mpr hx
  rw [hm] at hxA
  exact ((member_pairMask_iff c d x).mp hxA).elim hxc hxd

theorem unitPair_support {r : ℕ} (i j k : Fin r)
    (h : ((unitCoefficient i+unitCoefficient j : Fin r → CutReal) k)≠0) : k=i ∨ k=j := by
  by_cases hi : k=i
  · exact Or.inl hi
  · by_cases hj : k=j
    · exact Or.inr hj
    · exact False.elim (h (by
        change (if k=i then (1 : CutReal) else 0)+(if k=j then 1 else 0)=0
        rw [if_neg hi,if_neg hj,zero_add]))

theorem unitPair_admissible {n : ℕ} (i j : Fin (ProperClusterIndex.size n))
    (hij : Compat (cluster i) (cluster j)) :
    Admissible (unitCoefficient (K := CutReal) i+unitCoefficient j) := by
  refine ⟨fun k => add_nonneg ((TreeRayPoints.unit_admissible i).1 k)
    ((TreeRayPoints.unit_admissible j).1 k),?_⟩
  intro k l hk hl
  rcases unitPair_support i j k hk with hki | hkj <;>
    rcases unitPair_support i j l hl with hli | hlj
  · rw [hki,hli]; exact compatible_reflexive _
  · rw [hki,hlj]; exact hij
  · rw [hkj,hli]; exact compatible_symmetric hij
  · rw [hkj,hlj]; exact compatible_reflexive _

/-- This is the actual canonical coefficient noncollision implication for
four distinct leaves; the coefficient witnesses and their inequality are proved. -/
theorem balanced_pair_sums_ne {n q : ℕ} (hn : 3≤n)
    (v : Fin (ProperClusterIndex.size n) → Fin q → CutReal)
    (hNo : NoCompatibleCollisions (gram v))
    (a b c d : Fin n) (hab : a≠b) (hac : a≠c) (had : a≠d)
    (hbc : b≠c) (hbd : b≠d) (hcd : c≠d) :
    pairVector hn v a b hab+pairVector hn v c d hcd≠
      pairVector hn v a c hac+pairVector hn v b d hbd := by
  let i := pairIndex hn a b hab
  let j := pairIndex hn c d hcd
  let k := pairIndex hn a c hac
  let l := pairIndex hn b d hbd
  have hij : Compat (cluster i) (cluster j) := by
    rw [cluster_pairIndex,cluster_pairIndex]
    exact Or.inl (pairMasks_disjoint a b c d hac had hbc hbd)
  have hkl : Compat (cluster k) (cluster l) := by
    rw [cluster_pairIndex,cluster_pairIndex]
    exact Or.inl (pairMasks_disjoint a c b d hab had (Ne.symm hbc) hcd)
  intro he
  have hD : 0<n.choose 2-1 := by
    have h := denominator_positive (pairMask_proper hn a b hab)
    rwa [denominator_pairMask a b hab] at h
  have hcomb : combine v (unitCoefficient i+unitCoefficient j)=
      combine v (unitCoefficient k+unitCoefficient l) := by
    rw [CanonicalAmbientAction.combine_add_coefficients,
      CanonicalAmbientAction.combine_add_coefficients,combine_unit,combine_unit,combine_unit,combine_unit]
    funext t
    apply nat_left_cancel hD
    have hh := congrFun he t
    change pairScale n*v i t+pairScale n*v j t=
      pairScale n*v k t+pairScale n*v l t at hh
    change pairScale n*(v i t+v j t)=pairScale n*(v k t+v l t)
    simpa only [mul_add] using hh
  have hcoeff := hNo _ _ (unitPair_admissible i j hij) (unitPair_admissible k l hkl)
    ((CutEuclideanGram.coordinate_collision_iff (gram v) v (fun _ _ => rfl) _ _).mp hcomb)
  have hijne : i≠j := pairIndex_ne_of_missing hn a b c d a hab hcd (Or.inl rfl) hac had
  have hikne : i≠k := pairIndex_ne_of_missing hn a b a c b hab hac (Or.inr rfl) (Ne.symm hab) hbc
  have hilne : i≠l := pairIndex_ne_of_missing hn a b b d a hab hbd (Or.inl rfl) hab had
  have hc := congrFun hcoeff i
  change (if i=i then (1 : CutReal) else 0)+(if i=j then 1 else 0)=
    (if i=k then 1 else 0)+(if i=l then 1 else 0) at hc
  rw [if_pos rfl,if_neg hijne,if_neg hikne,if_neg hilne,add_zero,zero_add] at hc
  exact CutAtomCompletion.one_positive.ne' hc

theorem four_vector_balanced_norm {q : ℕ} (P Q R S : Fin q → CutReal) (a b c : CutReal)
    (hP : dot P P=a) (hQ : dot Q Q=a) (hR : dot R R=a) (hS : dot S S=a)
    (hPQ : dot P Q=c) (hRS : dot R S=c)
    (hPR : dot P R=b) (hPS : dot P S=b) (hQR : dot Q R=b) (hQS : dot Q S=b) :
    dot (P+Q-(R+S)) (P+Q-(R+S))=4*(a-2*b+c) := by
  rw [dot_sub_self]
  simp only [dot_add_left,dot_add_right,hP,hQ,hR,hS,hPQ,hRS,hPR,hPS,hQR,hQS,
    dot_comm Q P,dot_comm R P,dot_comm S P,dot_comm R Q,dot_comm S Q,dot_comm S R]
  ring

end PHI1Paper.TreeBalancedCollision
