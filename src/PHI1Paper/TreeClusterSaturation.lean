module

public import PHI1Paper.TreePairGramSource

@[expose] public section

/-! # Every cluster is forced by canonical pair images

The coefficients are the literal upper-triangle indicator of the cluster.
Its sum is the number of contained unordered pairs, obtained from the
already proved ordered-matrix identity rather than choosing an enumeration.
-/

namespace PHI1Paper.TreeClusterSaturation

open PhiMeans.ChoiceFree PHI1ACFree
open MaskAlgebra ClusterHeights SourceCentering SourceMetric SourceEuclidean
open NormalizedCompletion PHI1Choice.FiniteGram
open PHI1Equivariance.PermutationRepresentation PSDGram
open ProperTreeCoordinates GeneralTreeGram TreePairOrbits TreePairIncidence
open TreePairGramSource StructuredGramBounds FiniteOrthogonalCongruence

local instance : IsOrderedRing CutReal := CutScalars.orderedRing

private instance memberDecision {n : ℕ} (i : Fin n) (A : Mask n) :
    Decidable (Member i A) := inferInstanceAs (Decidable (bit A i=true))

def selection {n : ℕ} (A : Mask n) : PairIndex n → CutReal :=
  upperCoordinates (inside A)

theorem selection_eq {n : ℕ} (A : Mask n) (i : PairIndex n) :
    selection A i=if Member (pairAt i).1 A ∧ Member (pairAt i).2 A then 1 else 0 := by
  change inside A (pairAt i).1 (pairAt i).2=_
  rw [inside,if_neg (ne_of_lt (pairAt_lt i))]
  by_cases h : Member (pairAt i).1 A ∧ Member (pairAt i).2 A
  · rw [if_pos h,if_pos h]
  · rw [if_neg h,if_neg h]

theorem inside_symmetric {n : ℕ} (A : Mask n) (i j : Fin n) :
    inside (K := CutReal) A i j=inside A j i := by
  by_cases h : i=j
  · subst j
    rfl
  · simp only [inside,if_neg h,if_neg (Ne.symm h)]
    by_cases hm : Member i A ∧ Member j A
    · rw [if_pos hm,if_pos ⟨hm.2,hm.1⟩]
    · rw [if_neg hm,if_neg (fun hx => hm ⟨hx.2,hx.1⟩)]

theorem selection_squared_sum {n : ℕ} (A : Mask n) :
    dot (selection A) (selection A)=((card A).choose 2 : CutReal) := by
  have h := matDot_inside_nested (K := CutReal) (below_refl A)
  rw [matDot_upperCoordinates _ _ (inside_diagonal A) (inside_symmetric A)
    (inside_symmetric A)] at h
  exact nat_left_cancel (by decide : 0<2) h

theorem selection_sum {n : ℕ} (A : Mask n) :
    finSum (selection A)=((card A).choose 2 : CutReal) := by
  have he : dot (selection A) (selection A)=finSum (selection A) := by
    rw [IndexedCompletion.dot_eq_finSum]
    apply congrArg finSum
    funext i
    rw [selection_eq]
    split <;> ring
  exact he.symm.trans (selection_squared_sum A)

theorem pair_below_of_members {n : ℕ} (A : Mask n) (a b : Fin n)
    (ha : Member a A) (hb : Member b A) : Below (pairMask a b) A := by
  apply (below_iff_bits _ _).mpr
  intro i hi
  rcases (member_pairMask_iff a b i).mp hi with rfl | rfl
  · exact ha
  · exact hb

theorem denominator_add_pairs {n : ℕ} (A : Mask n) (hA : Proper A) :
    (denominator A : CutReal)+((card A).choose 2 : CutReal)=(n.choose 2 : CutReal) := by
  rw [← Nat.cast_add]
  exact congrArg (fun k : ℕ => (k : CutReal))
    (Nat.sub_add_cancel (choose_two_strict hA.1 hA.2).le)

theorem cluster_norm_cleared {n q : ℕ} (hn : 3≤n)
    (v : Fin (ProperClusterIndex.size n) → Fin q → CutReal)
    (hv : CompatibleEntries (gram v)) (A : Mask n) (hA : Proper A) :
    (n.choose 2 : CutReal)*(denominator A : CutReal)*(denominator A : CutReal)*
      dot (v (clusterIndex A hA)) (v (clusterIndex A hA))=
      (n.choose 2 : CutReal)*((card A).choose 2 : CutReal)-
        ((card A).choose 2 : CutReal)*((card A).choose 2 : CutReal) := by
  have he := hv (clusterIndex A hA) (clusterIndex A hA)
  rw [cluster_clusterIndex] at he
  change (n.choose 2 : CutReal)*(denominator A : CutReal)*(denominator A : CutReal)*
    gram v (clusterIndex A hA) (clusterIndex A hA)=_
  rw [he (Or.inr (Or.inl (below_refl A)))]
  exact nested_entry_cleared (Nat.le_trans (by decide) hn) hA hA (below_refl A)

theorem contained_pair_cross_cleared {n q : ℕ} (hn : 3≤n)
    (v : Fin (ProperClusterIndex.size n) → Fin q → CutReal)
    (hv : CompatibleEntries (gram v)) (A : Mask n) (hA : Proper A)
    (i : PairIndex n) (hi : Member (pairAt i).1 A ∧ Member (pairAt i).2 A) :
    (n.choose 2 : CutReal)*dot (v (clusterIndex A hA)) (indexedPairVectors hn v i)=1 := by
  let a := (pairAt i).1
  let b := (pairAt i).2
  have hab : a≠b := ne_of_lt (pairAt_lt i)
  have hbelow := pair_below_of_members A a b hi.1 hi.2
  have he := hv (pairIndex hn a b hab) (clusterIndex A hA)
  rw [cluster_pairIndex,cluster_clusterIndex] at he
  have he' : dot (v (clusterIndex A hA)) (v (pairIndex hn a b hab))=
      completion (pairMask a b) A :=
    (dot_comm _ _).trans (he (Or.inr (Or.inl hbelow)))
  have h := nested_entry_cleared (Nat.le_trans (by decide) hn)
    (pairMask_proper hn a b hab) hA hbelow
  rw [denominator_pairMask a b hab,card_pairMask a b hab,
    (show Nat.choose 2 2=1 by decide),Nat.cast_one] at h
  apply nat_left_cancel (denominator_positive hA)
  change (denominator A : CutReal)*((n.choose 2 : CutReal)*
    dot (v (clusterIndex A hA)) (fun j => pairScale n*v (pairIndex hn a b hab) j))=_
  rw [dot_scale_right_explicit,he']
  calc
    _ = (n.choose 2 : CutReal)*pairScale n*(denominator A : CutReal)*
        completion (pairMask a b) A := by ring
    _ = (n.choose 2 : CutReal)*1-1*((card A).choose 2 : CutReal) := h
    _ = (denominator A : CutReal)*1 := by
      rw [← denominator_add_pairs A hA]
      ring

theorem cluster_combination_cross_cleared {n q : ℕ} (hn : 3≤n)
    (v : Fin (ProperClusterIndex.size n) → Fin q → CutReal)
    (hv : CompatibleEntries (gram v)) (A : Mask n) (hA : Proper A) :
    (n.choose 2 : CutReal)*dot (v (clusterIndex A hA))
      (combine (indexedPairVectors hn v) (selection A))=((card A).choose 2 : CutReal) := by
  rw [dot_combine_right,IndexedCompletion.dot_eq_finSum,← finSum_mul_left]
  calc
    _ = finSum (selection A) := by
      apply congrArg finSum
      funext i
      rw [selection_eq]
      split
      · rename_i hi
        rw [one_mul,contained_pair_cross_cleared hn v hv A hA i hi]
      · rw [zero_mul,mul_zero]
    _ = _ := selection_sum A

def CanonicalPairGram {n q : ℕ} (hn : 3≤n)
    (v : Fin (ProperClusterIndex.size n) → Fin q → CutReal) : Prop :=
  ∀ i j, gram (indexedPairVectors hn v) i j=
    (if i=j then 1 else 0)-natInverse (n.choose 2)

theorem canonical_combination_norm_cleared {n q : ℕ} (hn : 3≤n)
    (v : Fin (ProperClusterIndex.size n) → Fin q → CutReal)
    (hpair : CanonicalPairGram hn v) (A : Mask n) :
    (n.choose 2 : CutReal)*
      dot (combine (indexedPairVectors hn v) (selection A))
        (combine (indexedPairVectors hn v) (selection A))=
      (n.choose 2 : CutReal)*((card A).choose 2 : CutReal)-
        ((card A).choose 2 : CutReal)*((card A).choose 2 : CutReal) := by
  have he : gram (indexedPairVectors hn v)=
      structured (@incidence n) 1 0 (-natInverse (n.choose 2)) := by
    funext i j
    rw [hpair]
    unfold structured
    ring
  rw [← CutCoordinates.form_eq_coordinate_pairing (gram (indexedPairVectors hn v))
    (indexedPairVectors hn v) (fun _ _ => rfl),he,structured_form,
    selection_squared_sum,selection_sum]
  simp only [one_mul,zero_mul,add_zero]
  calc
    _ = (n.choose 2 : CutReal)*((card A).choose 2 : CutReal)-
        ((n.choose 2 : CutReal)*natInverse (n.choose 2))*
          ((card A).choose 2 : CutReal)*((card A).choose 2 : CutReal) := by ring
    _ = _ := by rw [natInverse_cancel (Nat.choose_pos (Nat.le_trans (by decide) hn)),one_mul]

theorem cluster_saturation_cleared {n q : ℕ} (hn : 3≤n)
    (v : Fin (ProperClusterIndex.size n) → Fin q → CutReal)
    (hv : CompatibleEntries (gram v)) (hpair : CanonicalPairGram hn v)
    (A : Mask n) (hA : Proper A) :
    (fun j => (denominator A : CutReal)*v (clusterIndex A hA) j)=
      combine (indexedPairVectors hn v) (selection A) := by
  let z : Fin q → CutReal := fun j => (denominator A : CutReal)*v (clusterIndex A hA) j
  let w := combine (indexedPairVectors hn v) (selection A)
  have hzz : (n.choose 2 : CutReal)*dot z z=
      (n.choose 2 : CutReal)*((card A).choose 2 : CutReal)-
        ((card A).choose 2 : CutReal)*((card A).choose 2 : CutReal) := by
    change (n.choose 2 : CutReal)*dot (fun j => (denominator A : CutReal)*v (clusterIndex A hA) j)
      (fun j => (denominator A : CutReal)*v (clusterIndex A hA) j)=_
    rw [dot_scale_left,dot_scale_right_explicit]
    calc
      _ = (n.choose 2 : CutReal)*(denominator A : CutReal)*(denominator A : CutReal)*
        dot (v (clusterIndex A hA)) (v (clusterIndex A hA)) := by ring
      _ = _ := cluster_norm_cleared hn v hv A hA
  have hzw : (n.choose 2 : CutReal)*dot z w=
      (denominator A : CutReal)*((card A).choose 2 : CutReal) := by
    change (n.choose 2 : CutReal)*dot (fun j => (denominator A : CutReal)*v (clusterIndex A hA) j)
      (combine (indexedPairVectors hn v) (selection A))=_
    rw [dot_scale_left]
    calc
      _ = (denominator A : CutReal)*((n.choose 2 : CutReal)*
        dot (v (clusterIndex A hA)) (combine (indexedPairVectors hn v) (selection A))) := by ring
      _ = _ := by rw [cluster_combination_cross_cleared hn v hv A hA]
  have hww : (n.choose 2 : CutReal)*dot w w=
      (n.choose 2 : CutReal)*((card A).choose 2 : CutReal)-
        ((card A).choose 2 : CutReal)*((card A).choose 2 : CutReal) :=
    canonical_combination_norm_cleared hn v hpair A
  have hz : (n.choose 2 : CutReal)*dot (z-w) (z-w)=0 := by
    rw [dot_sub_self,dot_comm w z]
    calc
      _ = (n.choose 2 : CutReal)*dot z z-
        2*((n.choose 2 : CutReal)*dot z w)+(n.choose 2 : CutReal)*dot w w := by ring
      _ = 0 := by rw [hzz,hzw,hww,← denominator_add_pairs A hA]; ring
  have hz' : dot (z-w) (z-w)=0 :=
    nat_left_cancel (Nat.choose_pos (show 2≤n from Nat.le_trans (by decide) hn))
      (by rw [mul_zero]; exact hz)
  exact sub_eq_zero.mp ((CutEuclideanGram.dot_self_zero_iff (z-w)).mp hz')

theorem cluster_saturation {n q : ℕ} (hn : 3≤n)
    (v : Fin (ProperClusterIndex.size n) → Fin q → CutReal)
    (hv : CompatibleEntries (gram v)) (hpair : CanonicalPairGram hn v)
    (A : Mask n) (hA : Proper A) :
    v (clusterIndex A hA)=fun j => natInverse (denominator A)*
      combine (indexedPairVectors hn v) (selection A) j := by
  have h := cluster_saturation_cleared hn v hv hpair A hA
  funext j
  calc
    v (clusterIndex A hA) j=natInverse (denominator A)*
        ((denominator A : CutReal)*v (clusterIndex A hA) j) := by
      rw [← mul_assoc,mul_comm (natInverse _),natInverse_cancel (denominator_positive hA),one_mul]
    _ = _ := congrArg (fun x => natInverse (denominator A)*x) (congrFun h j)

/-- Once the pair Gram matrix is canonical, the compatible equations
force the Gram matrix on every proper cluster, in arbitrary target dimensions. -/
theorem full_gram_determined_by_pair_gram {n q d : ℕ} (hn : 3≤n)
    (v : Fin (ProperClusterIndex.size n) → Fin q → CutReal)
    (w : Fin (ProperClusterIndex.size n) → Fin d → CutReal)
    (hv : CompatibleEntries (gram v)) (hw : CompatibleEntries (gram w))
    (hcan : CanonicalPairGram hn v)
    (hpair : ∀ i j, gram (indexedPairVectors hn v) i j=gram (indexedPairVectors hn w) i j) :
    ∀ i j, gram v i j=gram w i j := by
  have hcanw : CanonicalPairGram hn w := fun i j => (hpair i j).symm.trans (hcan i j)
  have hvf (i : Fin (ProperClusterIndex.size n)) :=
    cluster_saturation hn v hv hcan (cluster i) (cluster_proper i)
  have hwf (i : Fin (ProperClusterIndex.size n)) :=
    cluster_saturation hn w hw hcanw (cluster i) (cluster_proper i)
  simp only [clusterIndex_cluster] at hvf hwf
  intro i j
  unfold gram
  rw [hvf i,hvf j,hwf i,hwf j,dot_scale_left,dot_scale_left,
    dot_scale_right_explicit,dot_scale_right_explicit]
  rw [gram_preserves_combinations (indexedPairVectors hn v) (indexedPairVectors hn w)
    hpair (selection (cluster i)) (selection (cluster j))]

end PHI1Paper.TreeClusterSaturation
