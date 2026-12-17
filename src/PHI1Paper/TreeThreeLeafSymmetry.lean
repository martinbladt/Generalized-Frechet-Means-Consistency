module

public import PHI1Paper.TreeSymmetricPairBounds

@[expose] public section

/-! # The three-leaf symmetric dimension boundary

There are only three pair rays at this boundary. Their difference eigenvalue
is a-b, and is positive by actual ray noncollision. The four-leaf balanced
eigenvalue is neither assumed nor used here.
-/

namespace PHI1Paper.TreeThreeLeafSymmetry

open PhiMeans.ChoiceFree PHI1ACFree
open MaskAlgebra SourceEuclidean NormalizedCompletion
open PHI1Choice.FiniteGram PHI1Equivariance.PermutationRepresentation PSDGram
open ProperTreeCoordinates GeneralTreeGram TreePairOrbits TreePairGramSource
open TreeBalancedCollision TreePairIncidence FiniteOrthogonalCongruence
open StructuredGramBounds StructuredGramRigidity TreePairStructuredMatrix

local instance : IsOrderedRing CutReal := CutScalars.orderedRing

theorem overlap_pair_vectors_ne {n q : ℕ} (hn : 3≤n)
    (v : Fin (ProperClusterIndex.size n) → Fin q → CutReal)
    (hNo : NoCompatibleCollisions (gram v))
    (a b c : Fin n) (hab : a≠b) (hac : a≠c) (hbc : b≠c) :
    pairVector hn v a b hab≠pairVector hn v a c hac := by
  let i := pairIndex hn a b hab
  let j := pairIndex hn a c hac
  have hij : i≠j := pairIndex_ne_of_missing hn a b a c b hab hac
    (Or.inr rfl) (Ne.symm hab) hbc
  intro he
  have hD : 0<n.choose 2-1 := by
    have h := denominator_positive (pairMask_proper hn a b hab)
    rwa [denominator_pairMask a b hab] at h
  have hcomb : combine v (unitCoefficient i)=combine v (unitCoefficient j) := by
    rw [combine_unit,combine_unit]
    funext t
    apply nat_left_cancel hD
    exact congrFun he t
  have hcoeff := hNo _ _ (TreeRayPoints.unit_admissible i) (TreeRayPoints.unit_admissible j)
    ((CutEuclideanGram.coordinate_collision_iff (gram v) v (fun _ _ => rfl) _ _).mp hcomb)
  have hc := congrFun hcoeff i
  change (if i=i then (1 : CutReal) else 0)=(if i=j then 1 else 0) at hc
  rw [if_pos rfl,if_neg hij] at hc
  exact CutAtomCompletion.one_positive.ne' hc

theorem two_vector_difference_norm {q : ℕ} (P Q : Fin q → CutReal) (a b : CutReal)
    (hP : dot P P=a) (hQ : dot Q Q=a) (hPQ : dot P Q=b) :
    dot (P-Q) (P-Q)=2*(a-b) := by
  rw [dot_sub_self,hP,hQ,hPQ,dot_comm Q P,hPQ]
  ring

set_option linter.unusedSimpArgs false in
theorem three_constant_gram {q : ℕ} (P Q R : Fin q → CutReal) (a b : CutReal)
    (hP : dot P P=a) (hQ : dot Q Q=a) (hR : dot R R=a)
    (hPQ : dot P Q=b) (hPR : dot P R=b) (hQR : dot Q R=b) :
    ∀ i j : Fin 3, gram (triple P Q R) i j=
      structured (fun _ : Fin 3 => fun _ : Fin 0 => (0 : CutReal)) (a-b) 0 b i j := by
  have h0 : triple P Q R 0=P := rfl
  have h1 : triple P Q R 1=Q := rfl
  have h2 : triple P Q R 2=R := rfl
  intro i j
  have hi : i=0 ∨ i=1 ∨ i=2 := by omega
  have hj : j=0 ∨ j=1 ∨ j=2 := by omega
  rcases hi with rfl | rfl | rfl <;> rcases hj with rfl | rfl | rfl
  all_goals simp only [gram,h0,h1,h2,structured,zero_mul,add_zero,
    show (0 : Fin 3)≠1 by decide,show (0 : Fin 3)≠2 by decide,
    show (1 : Fin 3)≠0 by decide,show (1 : Fin 3)≠2 by decide,
    show (2 : Fin 3)≠0 by decide,show (2 : Fin 3)≠1 by decide,
    ite_true,ite_false,mul_zero,mul_one,zero_add,
    hP,hQ,hR,hPQ,hPR,hQR,dot_comm Q P,dot_comm R P,dot_comm R Q]
  all_goals ring

theorem three_constant_rows {q : ℕ} (P Q R : Fin q → CutReal) (a b : CutReal)
    (hgram : ∀ i j : Fin 3, gram (triple P Q R) i j=
      structured (fun _ : Fin 3 => fun _ : Fin 0 => (0 : CutReal)) (a-b) 0 b i j) :
    ∀ i : Fin 3, dot (gram (triple P Q R) i) (fun _ => 1)=a+2*b := by
  intro i
  have hm := funext (hgram i)
  rw [hm,structured_row_dot,finSum_ones]
  simp only [mul_one,zero_mul,add_zero,Nat.cast_ofNat]
  ring

theorem three_leaf_dimension_and_pair_gram_rigidity (em : ∀ P : Prop, P ∨ ¬P)
    {q : ℕ} (v : Fin (ProperClusterIndex.size 3) → Fin q → CutReal)
    (hv : CompatibleEntries (gram v)) (hNo : NoCompatibleCollisions (gram v))
    (hInv : ∀ σ : Equiv.Perm (Fin 3), PSDPermutations.Invariant (gram v)
      (ProperTreeSymmetry.indexPermutation σ)) :
    2≤q ∧ (q<3 → ∀ i j : PairIndex 3,
      gram (indexedPairVectors (by decide : 3≤3) v) i j=
        (if i=j then 1 else 0)-natInverse (Nat.choose 3 2)) := by
  have hn : 3≤3 := by decide
  obtain ⟨b,hb⟩ := exists_common_pair_overlap hn v hInv
  let P := pairVector hn v (0 : Fin 3) 1 (by decide)
  let Q := pairVector hn v (0 : Fin 3) 2 (by decide)
  let R := pairVector hn v (1 : Fin 3) 2 (by decide)
  let a := 1-natInverse (Nat.choose 3 2)
  have hP : dot P P=a := pairVector_diagonal hn v hv 0 1 (by decide)
  have hQ : dot Q Q=a := pairVector_diagonal hn v hv 0 2 (by decide)
  have hR : dot R R=a := pairVector_diagonal hn v hv 1 2 (by decide)
  have hPQ : dot P Q=b := hb 0 1 2 (by decide) (by decide) (by decide)
  have hPR : dot P R=b := by
    change dot (pairVector hn v 0 1 (by decide)) (pairVector hn v 1 2 (by decide))=b
    rw [pairVector_comm hn v 0 1 (by decide)]
    exact hb 1 0 2 (by decide) (by decide) (by decide)
  have hQR : dot Q R=b := by
    change dot (pairVector hn v 0 2 (by decide)) (pairVector hn v 1 2 (by decide))=b
    rw [pairVector_comm hn v 0 2 (by decide),pairVector_comm hn v 1 2 (by decide)]
    exact hb 2 0 1 (by decide) (by decide) (by decide)
  have hneq : P≠Q := overlap_pair_vectors_ne hn v hNo 0 1 2 (by decide) (by decide) (by decide)
  have hp := dot_positive_of_ne_zero (P-Q) (fun h => hneq (sub_eq_zero.mp h))
  rw [two_vector_difference_norm P Q a b hP hQ hPQ] at hp
  have hlam : 0<a-b := by
    have hi := CutScalars.product_positive em _ _ (natInverse_positive (by decide : 0<2)) hp
    have hc : natInverse 2*(2 : CutReal)=1 := by
      rw [mul_comm]; exact natInverse_cancel (by decide)
    rw [← mul_assoc,hc,one_mul] at hi
    exact hi
  have hgram := three_constant_gram P Q R a b hP hQ hR hPQ hPR hQR
  have hrow := three_constant_rows P Q R a b hgram
  refine ⟨structured_dimension_lower_bound em (triple P Q R)
    (fun _ : Fin 3 => fun _ : Fin 0 => (0 : CutReal)) (a-b) 0 b hgram hlam (le_refl 0),?_⟩
  intro hq
  have hrho := row_sum_eq_zero_of_dimension_lt em (by decide : 0<3) (triple P Q R)
    (fun _ : Fin 3 => fun _ : Fin 0 => (0 : CutReal)) (a-b) 0 b (a+2*b)
    hgram hlam (le_refl 0) hrow hq
  have hcancel : (3 : CutReal)*natInverse (Nat.choose 3 2)=1 := natInverse_cancel (by decide)
  have hdelta : b+natInverse (Nat.choose 3 2)=0 := by
    apply nat_left_cancel (by decide : 0<2)
    calc
      (2 : CutReal)*(b+natInverse (Nat.choose 3 2))=
          (a+2*b)+(3*natInverse (Nat.choose 3 2)-1) := by dsimp [a]; ring
      _ = (2 : CutReal)*0 := by rw [hrho,hcancel,sub_self,zero_add,mul_zero]
  intro i j
  rw [indexed_pair_structured hn v hv b hb]
  unfold structured
  rw [hdelta,mul_zero,sub_zero,one_mul,zero_mul,add_zero]
  rfl

theorem fully_symmetric_pair_dimension_lower_bound (em : ∀ P : Prop, P ∨ ¬P)
    {n q : ℕ} (hn : 3≤n)
    (v : Fin (ProperClusterIndex.size n) → Fin q → CutReal)
    (hv : CompatibleEntries (gram v)) (hNo : NoCompatibleCollisions (gram v))
    (hInv : ∀ σ : Equiv.Perm (Fin n), PSDPermutations.Invariant (gram v)
      (ProperTreeSymmetry.indexPermutation σ)) : n.choose 2-1≤q := by
  by_cases hn3 : n=3
  · subst n
    exact (three_leaf_dimension_and_pair_gram_rigidity em v hv hNo hInv).1
  · exact TreeSymmetricPairBounds.fully_symmetric_pair_dimension_lower_bound em (by omega)
      v hv hNo hInv

theorem fully_symmetric_pair_gram_rigid (em : ∀ P : Prop, P ∨ ¬P)
    {n q : ℕ} (hn : 3≤n)
    (v : Fin (ProperClusterIndex.size n) → Fin q → CutReal)
    (hv : CompatibleEntries (gram v)) (hNo : NoCompatibleCollisions (gram v))
    (hInv : ∀ σ : Equiv.Perm (Fin n), PSDPermutations.Invariant (gram v)
      (ProperTreeSymmetry.indexPermutation σ)) (hq : q<n.choose 2) :
    ∀ i j : PairIndex n, gram (indexedPairVectors hn v) i j=
      (if i=j then 1 else 0)-natInverse (n.choose 2) := by
  by_cases hn3 : n=3
  · subst n
    exact (three_leaf_dimension_and_pair_gram_rigidity em v hv hNo hInv).2 hq
  · exact TreeSymmetricPairBounds.fully_symmetric_pair_gram_rigid em (by omega)
      v hv hNo hInv hq

end PHI1Paper.TreeThreeLeafSymmetry
