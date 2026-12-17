module

public import PHI1Paper.TreePairStructuredMatrix

@[expose] public section

/-! # Actual pair-ray lower bounds and equality rigidity for four or more leaves -/

namespace PHI1Paper.TreeSymmetricPairBounds

open PhiMeans.ChoiceFree PHI1ACFree
open MaskAlgebra SourceEuclidean NormalizedCompletion
open PHI1Choice.FiniteGram PHI1Equivariance.PermutationRepresentation PSDGram
open ProperTreeCoordinates GeneralTreeGram TreePairOrbits TreePairGramSource
open TreeBalancedCollision TreePairIncidence FiniteOrthogonalCongruence
open StructuredGramBounds StructuredGramRigidity TreePairStructuredMatrix

local instance : IsOrderedRing CutReal := CutScalars.orderedRing

theorem balanced_lambda_positive (em : ∀ P : Prop, P ∨ ¬P)
    {n q : ℕ} (hn : 3≤n)
    (v : Fin (ProperClusterIndex.size n) → Fin q → CutReal)
    (hv : CompatibleEntries (gram v)) (hNo : NoCompatibleCollisions (gram v))
    (b : CutReal) (hb : CommonPairOverlap hn v b)
    (a c x y : Fin n) (hac : a≠c) (hax : a≠x) (hay : a≠y)
    (hcx : c≠x) (hcy : c≠y) (hxy : x≠y) :
    0<1-2*(b+natInverse (n.choose 2)) := by
  let P := pairVector hn v a c hac
  let Q := pairVector hn v x y hxy
  let R := pairVector hn v a x hax
  let S := pairVector hn v c y hcy
  have hneq : P+Q≠R+S := balanced_pair_sums_ne hn v hNo a c x y hac hax hay hcx hcy hxy
  have hne : P+Q-(R+S)≠0 := fun h => hneq (sub_eq_zero.mp h)
  have hp : 0<dot (P+Q-(R+S)) (P+Q-(R+S)) := dot_positive_of_ne_zero _ hne
  have hPQ : dot P Q= -natInverse (n.choose 2) :=
    pairVector_disjoint hn v hv a c x y hac hxy hax hay hcx hcy
  have hRS : dot R S= -natInverse (n.choose 2) :=
    pairVector_disjoint hn v hv a x c y hax hcy hac hay (Ne.symm hcx) hxy
  have hPR : dot P R=b := hb a c x hac hax hcx
  have hPS : dot P S=b := by
    change dot (pairVector hn v a c hac) (pairVector hn v c y hcy)=b
    rw [pairVector_comm hn v a c hac]
    exact hb c a y (Ne.symm hac) hcy hay
  have hQR : dot Q R=b := by
    change dot (pairVector hn v x y hxy) (pairVector hn v a x hax)=b
    rw [pairVector_comm hn v a x hax]
    exact hb x y a hxy (Ne.symm hax) (Ne.symm hay)
  have hQS : dot Q S=b := by
    change dot (pairVector hn v x y hxy) (pairVector hn v c y hcy)=b
    rw [pairVector_comm hn v x y hxy,pairVector_comm hn v c y hcy]
    exact hb y x c (Ne.symm hxy) (Ne.symm hcy) (Ne.symm hcx)
  have hnorm := four_vector_balanced_norm P Q R S (1-natInverse (n.choose 2)) b
    (-natInverse (n.choose 2))
    (pairVector_diagonal hn v hv a c hac) (pairVector_diagonal hn v hv x y hxy)
    (pairVector_diagonal hn v hv a x hax) (pairVector_diagonal hn v hv c y hcy)
    hPQ hRS hPR hPS hQR hQS
  rw [hnorm] at hp
  have he : (1-natInverse (n.choose 2)-2*b+-natInverse (n.choose 2))=
      1-2*(b+natInverse (n.choose 2)) := by ring
  rw [he] at hp
  have hi := CutScalars.product_positive em _ _ (natInverse_positive (by decide : 0<4)) hp
  have hc : natInverse 4*(4 : CutReal)=1 := by
    rw [mul_comm]; exact natInverse_cancel (by decide)
  rw [← mul_assoc,hc,one_mul] at hi
  exact hi

theorem four_leaf_lambda_positive (em : ∀ P : Prop, P ∨ ¬P)
    {n q : ℕ} (hn : 4≤n)
    (v : Fin (ProperClusterIndex.size n) → Fin q → CutReal)
    (hv : CompatibleEntries (gram v)) (hNo : NoCompatibleCollisions (gram v))
    (b : CutReal) (hb : CommonPairOverlap (by omega : 3≤n) v b) :
    0<1-2*(b+natInverse (n.choose 2)) := by
  let a : Fin n := ⟨0,by omega⟩
  let c : Fin n := ⟨1,by omega⟩
  let x : Fin n := ⟨2,by omega⟩
  let y : Fin n := ⟨3,by omega⟩
  apply balanced_lambda_positive em (by omega) v hv hNo b hb a c x y
  all_goals intro h; have hh := congrArg Fin.val h; dsimp [a,c,x,y] at hh; omega

theorem structured_dimension_pred (em : ∀ P : Prop, P ∨ ¬P)
    {m q k : ℕ} (w : Fin m → Fin q → CutReal)
    (z : Fin m → Fin k → CutReal) (lam delta constant : CutReal)
    (h : ∀ i j, gram w i j=structured z lam delta constant i j)
    (hlam : 0<lam) (hdelta : 0≤delta) : m-1≤q := by
  cases m with
  | zero => exact Nat.zero_le q
  | succ m => exact structured_dimension_lower_bound em w z lam delta constant h hlam hdelta

theorem fully_symmetric_pair_dimension_lower_bound (em : ∀ P : Prop, P ∨ ¬P)
    {n q : ℕ} (hn : 4≤n)
    (v : Fin (ProperClusterIndex.size n) → Fin q → CutReal)
    (hv : CompatibleEntries (gram v)) (hNo : NoCompatibleCollisions (gram v))
    (hInv : ∀ σ : Equiv.Perm (Fin n), PSDPermutations.Invariant (gram v)
      (ProperTreeSymmetry.indexPermutation σ)) : n.choose 2-1≤q := by
  have hn3 : 3≤n := by omega
  obtain ⟨b,hb⟩ := exists_common_pair_overlap hn3 v hInv
  have h := structured_dimension_pred em (indexedPairVectors hn3 v) incidence
    (1-2*(b+natInverse (n.choose 2))) (b+natInverse (n.choose 2)) (-natInverse (n.choose 2))
    (indexed_pair_structured hn3 v hv b hb)
    (four_leaf_lambda_positive em hn v hv hNo b hb)
    (overlap_shift_nonnegative em hn3 v hv b hb)
  simpa only [upperPairs_length] using h

theorem fully_symmetric_pair_gram_rigid (em : ∀ P : Prop, P ∨ ¬P)
    {n q : ℕ} (hn : 4≤n)
    (v : Fin (ProperClusterIndex.size n) → Fin q → CutReal)
    (hv : CompatibleEntries (gram v)) (hNo : NoCompatibleCollisions (gram v))
    (hInv : ∀ σ : Equiv.Perm (Fin n), PSDPermutations.Invariant (gram v)
      (ProperTreeSymmetry.indexPermutation σ)) (hq : q<n.choose 2) :
    ∀ i j : PairIndex n, gram (indexedPairVectors (by omega : 3≤n) v) i j=
      (if i=j then 1 else 0)-natInverse (n.choose 2) := by
  have hn3 : 3≤n := by omega
  obtain ⟨b,hb⟩ := exists_common_pair_overlap hn3 v hInv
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

end PHI1Paper.TreeSymmetricPairBounds
