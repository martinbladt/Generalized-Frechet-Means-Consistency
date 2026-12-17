module

public import PHI1ACFree.Native.ChoiceFreePHI1TreeClusterGeometry
@[expose] public section

/-! # Exact unordered-pair coordinate / matrix bridge

The pair of distinct leaves is the explicit two-element list quotient.
No endpoints of an arbitrary pair are selected. Finite Kronecker expansion
shows that every unordered coordinate occurs exactly twice in matrix sums.
-/

namespace PhiMeans.ChoiceFree.TreeMatrixBridge

open TreeClusters TreeAffine TreeLeafAction TreeClusterGeometry

variable {n N : ℕ}

private instance memberDecision (i : Fin n) (A : Finset (Fin n)) :
    Decidable (Member i A) := inferInstanceAs (Decidable (i ∈ A.val))

private def finiteAll {m : ℕ} (P : Fin m → Prop) (h : ∀ i, Decidable (P i)) :
    Decidable (∀ i, P i) :=
  match m with
  | 0 => .isTrue (fun i => Fin.elim0 i)
  | m+1 =>
    match h 0, finiteAll (fun i : Fin m => P i.succ) (fun i => h i.succ) with
    | .isFalse hn, _ => .isFalse (fun H => hn (H 0))
    | _, .isFalse hn => .isFalse (fun H => hn (fun i => H i.succ))
    | .isTrue h0, .isTrue hs => .isTrue (fun i => Fin.cases h0 hs i)

private instance includedDecision (A B : Finset (Fin n)) : Decidable (Included A B) :=
  finiteAll (fun i => Member i A → Member i B) (fun _ => inferInstance)

/-- The literal unordered pair of two distinct leaves. -/
def pairOfNe (i j : Fin n) (h : i ≠ j) : LeafPair n :=
  ⟨⟨([i,j] : List (Fin n)), by
      apply List.nodup_cons.mpr
      exact ⟨fun hi => h (List.mem_singleton.mp hi), List.nodup_singleton j⟩⟩, rfl⟩

theorem member_pairOfNe (i j : Fin n) (h : i ≠ j) (k : Fin n) :
    Member k (pairOfNe i j h).1 ↔ k = i ∨ k = j := by
  change k ∈ ([i,j] : List (Fin n)) ↔ _
  exact List.mem_cons.trans (or_congr Iff.rfl List.mem_singleton)

/-- Two distinct members determine a two-element leaf set. -/
theorem pairOfNe_eq (i j : Fin n) (h : i ≠ j) (A : LeafPair n)
    (hi : Member i A.1) (hj : Member j A.1) : pairOfNe i j h = A := by
  rcases A with ⟨⟨s,hs⟩,hc⟩
  revert hs hc hi hj
  refine Quotient.inductionOn s ?_
  intro l hs hc hi hj
  change l.length = 2 at hc
  cases l with
  | nil => exact False.elim (Nat.noConfusion hc)
  | cons a l =>
    cases l with
    | nil => exact False.elim (Nat.noConfusion (Nat.succ.inj hc))
    | cons b l =>
      cases l with
      | cons c l => exfalso; simp only [List.length_cons] at hc; omega
      | nil =>
        change i ∈ ([a,b] : List (Fin n)) at hi
        change j ∈ ([a,b] : List (Fin n)) at hj
        have hi' : i=a ∨ i=b := List.mem_cons.mp hi |>.imp_right List.mem_singleton.mp
        have hj' : j=a ∨ j=b := List.mem_cons.mp hj |>.imp_right List.mem_singleton.mp
        apply Subtype.ext
        apply Finset.eq_of_veq
        rcases hi' with rfl | rfl <;> rcases hj' with rfl | rfl
        · exact (h rfl).elim
        · rfl
        · exact Quotient.sound (List.Perm.swap _ _ [])
        · exact (h rfl).elim

theorem pairOfNe_symm (i j : Fin n) (h : i ≠ j) :
    pairOfNe i j h = pairOfNe j i h.symm := by
  apply pairOfNe_eq
  · exact (member_pairOfNe j i h.symm i).mpr (.inr rfl)
  · exact (member_pairOfNe j i h.symm j).mpr (.inl rfl)

/-- Existence of endpoints is used only inside propositions, not as a selector. -/
theorem exists_pairOfNe (A : LeafPair n) :
    ∃ i j : Fin n, ∃ h : i ≠ j, pairOfNe i j h = A := by
  rcases A with ⟨⟨s,hs⟩,hc⟩
  revert hs hc
  refine Quotient.inductionOn s ?_
  intro l hs hc
  change l.length = 2 at hc
  cases l with
  | nil => exact False.elim (Nat.noConfusion hc)
  | cons a l =>
    cases l with
    | nil => exact False.elim (Nat.noConfusion (Nat.succ.inj hc))
    | cons b l =>
      cases l with
      | cons c l => exfalso; simp only [List.length_cons] at hc; omega
      | nil =>
        have hab : a ≠ b := fun he => (List.nodup_cons.mp hs).1
          (List.mem_singleton.mpr he)
        exact ⟨a,b,hab,rfl⟩

section Algebra
variable {K : Type*} [CommRing K]

/-- The actual matrix corresponding to unordered-pair coordinates. -/
def matrixOfCoordinates (pairs : Fin N ≃ LeafPair n) (x : Fin N → K) : Matrix K n :=
  fun i j => if h : i=j then 0 else x (pairs.symm (pairOfNe i j h))

theorem matrixOfCoordinates_diagonal (pairs : Fin N ≃ LeafPair n) (x : Fin N → K)
    (i : Fin n) : matrixOfCoordinates pairs x i i = 0 := dif_pos rfl

theorem matrixOfCoordinates_symmetric (pairs : Fin N ≃ LeafPair n) (x : Fin N → K)
    (i j : Fin n) : matrixOfCoordinates pairs x i j = matrixOfCoordinates pairs x j i := by
  by_cases h : i=j
  · subst j; rfl
  · unfold matrixOfCoordinates
    rw [dif_neg h,dif_neg (Ne.symm h),pairOfNe_symm i j h]

/-- The coordinate-to-matrix map loses no information. -/
theorem matrixOfCoordinates_injective (pairs : Fin N ≃ LeafPair n) :
    Function.Injective (matrixOfCoordinates (K := K) pairs) := by
  intro x y he
  funext k
  obtain ⟨i,j,h,hpair⟩ := exists_pairOfNe (pairs k)
  have H := congrArg (fun D : Matrix K n => D i j) he
  change matrixOfCoordinates pairs x i j = matrixOfCoordinates pairs y i j at H
  unfold matrixOfCoordinates at H
  rw [dif_neg h,dif_neg h,hpair,Equiv.symm_apply_apply] at H
  exact H

/-- The bridge is an actual linear map. -/
def matrixOfCoordinatesLinear (pairs : Fin N ≃ LeafPair n) :
    (Fin N → K) →ₗ[K] Matrix K n where
  toFun := matrixOfCoordinates pairs
  map_add' x y := by
    funext i j
    by_cases h : i=j
    · subst j
      change matrixOfCoordinates pairs (x+y) i i =
        matrixOfCoordinates pairs x i i+matrixOfCoordinates pairs y i i
      rw [matrixOfCoordinates_diagonal,matrixOfCoordinates_diagonal,
        matrixOfCoordinates_diagonal,add_zero]
    · change matrixOfCoordinates pairs (x+y) i j =
        matrixOfCoordinates pairs x i j+matrixOfCoordinates pairs y i j
      unfold matrixOfCoordinates
      rw [dif_neg h,dif_neg h,dif_neg h]
      rfl
  map_smul' c x := by
    funext i j
    by_cases h : i=j
    · subst j
      change matrixOfCoordinates pairs (c • x) i i = c*matrixOfCoordinates pairs x i i
      rw [matrixOfCoordinates_diagonal,matrixOfCoordinates_diagonal,mul_zero]
    · change matrixOfCoordinates pairs (c • x) i j = c*matrixOfCoordinates pairs x i j
      unfold matrixOfCoordinates
      rw [dif_neg h,dif_neg h]
      rfl

private theorem pair_index_iff (pairs : Fin N ≃ LeafPair n) (i j : Fin n)
    (h : i ≠ j) (k : Fin N) :
    (Member i (pairs k).1 ∧ Member j (pairs k).1) ↔
      k = pairs.symm (pairOfNe i j h) := by
  constructor
  · intro hm
    have he := pairOfNe_eq i j h (pairs k) hm.1 hm.2
    calc
      k = pairs.symm (pairs k) := (pairs.symm_apply_apply k).symm
      _ = pairs.symm (pairOfNe i j h) := congrArg pairs.symm he.symm
  · intro he
    subst k
    rw [Equiv.apply_symm_apply]
    exact ⟨(member_pairOfNe i j h i).mpr (.inl rfl),
      (member_pairOfNe i j h j).mpr (.inr rfl)⟩

/-- Finite expansion of each matrix entry in unordered pair indicators. -/
theorem matrixOfCoordinates_expansion (pairs : Fin N ≃ LeafPair n) (x : Fin N → K)
    (i j : Fin n) :
    matrixOfCoordinates pairs x i j =
      sumFin (fun k => if i=j then 0 else
        if Member i (pairs k).1 ∧ Member j (pairs k).1 then x k else 0) := by
  by_cases h : i=j
  · subst j
    rw [matrixOfCoordinates_diagonal]
    have he : (fun k : Fin N => if i=i then (0 : K) else
        if Member i (pairs k).1 ∧ Member i (pairs k).1 then x k else 0) = fun _ => 0 := by
      funext k
      exact if_pos rfl
    rw [he,sumFin_zero]
  · rw [matrixOfCoordinates,dif_neg h]
    let a := pairs.symm (pairOfNe i j h)
    have he : (fun k : Fin N => if i=j then (0 : K) else
        if Member i (pairs k).1 ∧ Member j (pairs k).1 then x k else 0) =
        fun k => if k=a then x a else 0 := by
      funext k
      rw [if_neg h]
      by_cases hk : k=a
      · subst k
        rw [if_pos ((pair_index_iff pairs i j h a).mpr rfl),if_pos rfl]
      · rw [if_neg (fun hm => hk ((pair_index_iff pairs i j h k).mp hm)),if_neg hk]
    rw [he,sumFin_single]

private theorem pair_indicator_sum (A : LeafPair n) (a : K) :
    sumFin (fun i => sumFin (fun j => if i=j then 0 else
      if Member i A.1 ∧ Member j A.1 then a else 0)) = 2*a := by
  have he (i j : Fin n) : (if i=j then 0 else
      if Member i A.1 ∧ Member j A.1 then a else 0) =
      a*(if i=j then 0 else if Member i A.1 ∧ Member j A.1 then (1 : K) else 0) := by
    by_cases h : i=j
    · rw [if_pos h,if_pos h,mul_zero]
    · rw [if_neg h,if_neg h]
      by_cases hm : Member i A.1 ∧ Member j A.1
      · rw [if_pos hm,if_pos hm,mul_one]
      · rw [if_neg hm,if_neg hm,mul_zero]
  rw [sumFin_congr (fun i => sumFin_congr (he i))]
  rw [sumFin_congr (fun i => sumFin_mul_left a _),sumFin_mul_left]
  change a * matrixSum (fun i j => if i=j then 0 else
    if Member i A.1 ∧ Member j A.1 then (1 : K) else 0) = _
  erw [sum_inside_ordered (K := K) A.1]
  rw [A.2,orderedCount]
  ring

/-- Each unordered coordinate contributes twice to the full matrix sum. -/
theorem matrixOfCoordinates_sum (pairs : Fin N ≃ LeafPair n) (x : Fin N → K) :
    matrixSum (matrixOfCoordinates pairs x) = 2*sumFin x := by
  unfold matrixSum
  rw [sumFin_congr (fun i => sumFin_congr (matrixOfCoordinates_expansion pairs x i))]
  rw [sumFin_congr (fun i => sumFin_swap _),sumFin_swap]
  rw [sumFin_congr (fun k => pair_indicator_sum (pairs k) (x k)),sumFin_mul_left]

/-- Matrix squared distance is exactly twice unordered-coordinate squared distance. -/
theorem matrixOfCoordinates_squaredDistance (pairs : Fin N ≃ LeafPair n)
    (x y : Fin N → K) :
    matrixSquaredDistance (matrixOfCoordinates pairs x) (matrixOfCoordinates pairs y) =
      2*TreeLeafAction.squaredDistance x y := by
  have he (i j : Fin n) :
      (matrixOfCoordinates pairs x i j-matrixOfCoordinates pairs y i j)^2 =
      matrixOfCoordinates pairs (fun k => (x k-y k)^2) i j := by
    by_cases h : i=j
    · subst j
      rw [matrixOfCoordinates_diagonal,matrixOfCoordinates_diagonal,
        matrixOfCoordinates_diagonal,sub_self,zero_pow (by decide : (2 : ℕ) ≠ 0)]
    · rw [matrixOfCoordinates,dif_neg h,matrixOfCoordinates,dif_neg h,
        matrixOfCoordinates,dif_neg h]
  unfold matrixSquaredDistance
  rw [sumFin_congr (fun i => sumFin_congr (he i))]
  exact matrixOfCoordinates_sum pairs _

/-- Literal cluster coordinates, with zero at the pairs internal to the cluster. -/
def clusterCoordinates (pairs : Fin N ≃ LeafPair n) (A : Finset (Fin n))
    (a : K) : Fin N → K := fun k => if Included (pairs k).1 A then 0 else a

private theorem pair_included_iff (i j : Fin n) (h : i ≠ j) (A : Finset (Fin n)) :
    Included (pairOfNe i j h).1 A ↔ Member i A ∧ Member j A := by
  constructor
  · intro H
    exact ⟨H i ((member_pairOfNe i j h i).mpr (.inl rfl)),
      H j ((member_pairOfNe i j h j).mpr (.inr rfl))⟩
  · intro H k hk
    rcases (member_pairOfNe i j h k).mp hk with rfl | rfl
    · exact H.1
    · exact H.2

/-- The two concrete cluster representations coincide entry by entry. -/
theorem matrixOfCoordinates_cluster (pairs : Fin N ≃ LeafPair n)
    (A : Finset (Fin n)) (a : K) :
    matrixOfCoordinates pairs (clusterCoordinates pairs A a) = clusterVector A a := by
  funext i j
  by_cases h : i=j
  · subst j
    rw [matrixOfCoordinates_diagonal]
    exact (if_pos rfl).symm
  · rw [matrixOfCoordinates,dif_neg h]
    unfold clusterCoordinates
    rw [Equiv.apply_symm_apply]
    unfold clusterVector
    rw [if_neg h]
    by_cases hm : Member i A ∧ Member j A
    · rw [if_pos ((pair_included_iff i j h A).mpr hm),if_pos hm]
    · rw [if_neg (fun hp => hm ((pair_included_iff i j h A).mp hp)),if_neg hm]

theorem matrixOfCoordinates_constant (pairs : Fin N ≃ LeafPair n) (a : K) :
    matrixOfCoordinates pairs (fun _ => a) = equidistant (n := n) a := by
  funext i j
  by_cases h : i=j
  · subst j
    rw [matrixOfCoordinates_diagonal]
    exact (if_pos rfl).symm
  · unfold matrixOfCoordinates equidistant
    rw [dif_neg h,if_neg h]

end Algebra

section Native

private theorem two_cancel_one (s : CutReal) (hs : 2*s=2) : s=1 := by
  have htwo := reciprocalNat_inverse 2 (by decide : 0 < 2)
  rw [Nat.cast_ofNat] at htwo
  calc
    s = (2*reciprocalNat 2)*s := by rw [htwo,one_mul]
    _ = reciprocalNat 2*(2*s) := by ring
    _ = reciprocalNat 2*2 := congrArg (fun t => reciprocalNat 2*t) hs
    _ = 1 := (mul_comm _ _).trans htwo

def normalizedClusterCoordinates (pairs : Fin N ≃ LeafPair n)
    (A : Finset (Fin n)) : Fin N → CutReal :=
  clusterCoordinates pairs A (reciprocalNat (n.choose 2-A.card.choose 2))

theorem matrixOfCoordinates_normalizedCluster (pairs : Fin N ≃ LeafPair n)
    (A : Finset (Fin n)) :
    matrixOfCoordinates pairs (normalizedClusterCoordinates pairs A) = normalizedCluster A :=
  matrixOfCoordinates_cluster pairs A _

theorem normalizedClusterCoordinates_sum (pairs : Fin N ≃ LeafPair n)
    {A : Finset (Fin n)} (hA : IsCl A) :
    sumFin (normalizedClusterCoordinates pairs A) = 1 := by
  apply two_cancel_one
  calc
    _ = matrixSum (matrixOfCoordinates pairs (normalizedClusterCoordinates pairs A)) :=
      (matrixOfCoordinates_sum pairs _).symm
    _ = matrixSum (normalizedCluster A) := congrArg matrixSum
      (matrixOfCoordinates_normalizedCluster pairs A)
    _ = 2 := (normalizedCluster_mem hA).2

/-- The actual cluster point lies in the existing unordered-coordinate slice. -/
def normalizedClusterPoint (pairs : Fin N ≃ LeafPair n)
    {A : Finset (Fin n)} (hA : IsCl A) : Slice CutReal N :=
  ⟨normalizedClusterCoordinates pairs A, normalizedClusterCoordinates_sum pairs hA⟩

theorem normalizedEquidistantCoordinates_sum (pairs : Fin N ≃ LeafPair n)
    (hn : 2 ≤ n) : sumFin (fun _ : Fin N => reciprocalNat (n.choose 2)) = 1 := by
  apply two_cancel_one
  calc
    _ = matrixSum (matrixOfCoordinates pairs (fun _ : Fin N => reciprocalNat (n.choose 2))) :=
      (matrixOfCoordinates_sum pairs _).symm
    _ = orderedCount (K := CutReal) n*reciprocalNat (n.choose 2) := by
      rw [matrixOfCoordinates_constant,matrixSum_equidistant]
    _ = 2 := by
      rw [orderedCount_choose,mul_assoc,reciprocalNat_inverse _ (Nat.choose_pos hn),mul_one]

def normalizedEquidistantPoint (pairs : Fin N ≃ LeafPair n)
    (hn : 2 ≤ n) : Slice CutReal N :=
  ⟨fun _ => reciprocalNat (n.choose 2), normalizedEquidistantCoordinates_sum pairs hn⟩

end Native
end PhiMeans.ChoiceFree.TreeMatrixBridge
