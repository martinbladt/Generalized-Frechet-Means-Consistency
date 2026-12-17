module

public import PHI1ACFree.Native.ChoiceFreePHI1TreeLeafAction
@[expose] public section

/-! # Actual cluster vectors and their Euclidean radius

All finite sums below are the explicit recursive `sumFin`; membership is read
from the multiset behind a finite leaf set.  We use symmetric matrices with
zero diagonal. Their ordered-pair squared distance is twice the Euclidean
squared distance in unordered-pair coordinates.
-/

namespace PhiMeans.ChoiceFree.TreeClusterGeometry

open TreeClusters TreeAffine TreeLeafAction

variable {n : ℕ}

private instance memberDecision (i : Fin n) (A : Finset (Fin n)) :
    Decidable (Member i A) := inferInstanceAs (Decidable (i ∈ A.val))

private def listMemberDecision (i : Fin n) : (l : List (Fin n)) → Decidable (i ∈ l)
  | [] => isFalse List.not_mem_nil
  | a :: l =>
    match (inferInstance : Decidable (i=a)) with
    | isTrue h => isTrue (List.mem_cons.mpr (Or.inl h))
    | isFalse h =>
      match listMemberDecision i l with
      | isTrue hi => isTrue (List.mem_cons_of_mem a hi)
      | isFalse hi => isFalse (fun hmem => (List.mem_cons.mp hmem).elim h hi)

private local instance (priority := 2500) (i : Fin n) (l : List (Fin n)) :
    Decidable (i ∈ l) := listMemberDecision i l

section FiniteSums
variable {K : Type*} [CommRing K]

private theorem sum_const (n : ℕ) (a : K) :
    sumFin (fun _ : Fin n => a) = (n : K)*a := by
  induction n with
  | zero => rw [Nat.cast_zero]; exact (zero_mul a).symm
  | succ n ih =>
    change a + sumFin (fun _ : Fin n => a) = (↑(n+1) : K)*a
    rw [ih, Nat.cast_add, Nat.cast_one]
    ring

private theorem sum_sub {m : ℕ} (a b : Fin m → K) :
    sumFin (fun i => a i-b i) = sumFin a-sumFin b := by
  induction m with
  | zero => exact (sub_self 0).symm
  | succ m ih =>
    change (a 0-b 0)+sumFin (fun i : Fin m => a i.succ-b i.succ) =
      (a 0+sumFin (fun i : Fin m => a i.succ))-
      (b 0+sumFin (fun i : Fin m => b i.succ))
    rw [ih]
    abel

private theorem list_member_sum (l : List (Fin n)) (hl : l.Nodup) :
    sumFin (fun i => if i ∈ l then (1 : K) else 0) = (l.length : K) := by
  induction l with
  | nil =>
    have he : (fun i : Fin n => if i ∈ ([] : List (Fin n)) then (1 : K) else 0) =
        fun _ => 0 := funext (fun _ => if_neg List.not_mem_nil)
    rw [he, sumFin_zero, List.length_nil, Nat.cast_zero]
  | cons a l ih =>
    have hh := List.nodup_cons.mp hl
    have he : (fun i => if i ∈ a :: l then (1 : K) else 0) =
        fun i => (if i = a then 1 else 0)+(if i ∈ l then 1 else 0) := by
      funext i
      by_cases hia : i = a
      · subst i
        rw [if_pos List.mem_cons_self, if_pos rfl, if_neg hh.1, add_zero]
      · rw [if_neg hia]
        by_cases hil : i ∈ l
        · rw [if_pos (List.mem_cons_of_mem a hil), if_pos hil, zero_add]
        · rw [if_neg (fun hi => (List.mem_cons.mp hi).elim hia hil), if_neg hil, zero_add]
    rw [he, sumFin_add, sumFin_single, ih hh.2, List.length_cons,
      Nat.cast_add, Nat.cast_one]
    ring

/-- The actual number of marked leaves, without a generic finite-universe sum. -/
theorem member_sum (A : Finset (Fin n)) :
    sumFin (fun i => if Member i A then (1 : K) else 0) = (A.card : K) := by
  rcases A with ⟨s,hs⟩
  revert hs
  refine Quotient.inductionOn s ?_
  intro l hl
  change sumFin (fun i : Fin n => if Member i (⟨(l : Multiset (Fin n)),hl⟩ : Finset (Fin n)) then (1 : K) else 0) = (l.length : K)
  have he : (fun i : Fin n => if Member i (⟨(l : Multiset (Fin n)),hl⟩ : Finset (Fin n)) then (1 : K) else 0) =
      fun i => if i ∈ l then (1 : K) else 0 := by
    funext i
    by_cases hi : i ∈ l
    · have hm : Member i (⟨(l : Multiset (Fin n)),hl⟩ : Finset (Fin n)) := hi
      rw [if_pos hm,if_pos hi]
    · have hm : ¬ Member i (⟨(l : Multiset (Fin n)),hl⟩ : Finset (Fin n)) := hi
      rw [if_neg hm,if_neg hi]
  rw [he]
  exact list_member_sum (K := K) l hl

/-- Matrix coordinates, indexed by ordered leaf pairs. -/
abbrev Matrix (K : Type*) (n : ℕ) := Fin n → Fin n → K

/-- The zero-diagonal equidistant vector of level `a`. -/
def equidistant (a : K) : Matrix K n := fun i j => if i = j then 0 else a

/-- The cluster vector of level `a`: zero within the cluster, `a` elsewhere. -/
def clusterVector (A : Finset (Fin n)) (a : K) : Matrix K n :=
  fun i j => if i = j then 0 else if Member i A ∧ Member j A then 0 else a

def matrixSum (x : Matrix K n) : K := sumFin (fun i => sumFin (x i))

def matrixDot (x y : Matrix K n) : K :=
  sumFin (fun i => sumFin (fun j => x i j*y i j))

def matrixSquaredDistance (x y : Matrix K n) : K :=
  sumFin (fun i => sumFin (fun j => (x i j-y i j)^2))

/-- The scalar polynomial for the number of ordered distinct pairs. -/
def orderedCount (m : ℕ) : K := (m : K)*((m : K)-1)

private theorem sum_diagonal_deleted (i : Fin n) (f : Fin n → K) :
    sumFin (fun j => if i = j then 0 else f j) = sumFin f-f i := by
  have he : (fun j => if i = j then 0 else f j) =
      fun j => f j-(if j = i then f i else 0) := by
    funext j
    by_cases hji : j = i
    · subst j
      rw [if_pos rfl, if_pos rfl, sub_self]
    · rw [if_neg (Ne.symm hji), if_neg hji, sub_zero]
  rw [he, sum_sub, sumFin_single]

/-- Counting ordered pairs in a cluster is a finite polynomial identity. -/
theorem sum_inside_ordered (A : Finset (Fin n)) :
    matrixSum (fun i j => if i = j then 0 else
      if Member i A ∧ Member j A then (1 : K) else 0) =
    orderedCount (K := K) A.card := by
  unfold matrixSum
  have hi (i : Fin n) :
      sumFin (fun j => if i = j then 0 else
        if Member i A ∧ Member j A then (1 : K) else 0) =
      (if Member i A then (1 : K) else 0)*((A.card : K)-1) := by
    by_cases hm : Member i A
    · have he : (fun j => if Member i A ∧ Member j A then (1 : K) else 0) =
          fun j => if Member j A then 1 else 0 := by
        funext j
        by_cases hj : Member j A
        · rw [if_pos ⟨hm,hj⟩, if_pos hj]
        · rw [if_neg (fun h => hj h.2), if_neg hj]
      rw [sum_diagonal_deleted, he, member_sum, if_pos hm, one_mul, if_pos ⟨hm,hm⟩]
    · have he : (fun j => if i = j then 0 else
          if Member i A ∧ Member j A then (1 : K) else 0) = fun _ => 0 := by
        funext j
        simp only [if_neg (show ¬ (Member i A ∧ Member j A) from fun h => hm h.1), ite_self]
      rw [he, sumFin_zero, if_neg hm, zero_mul]
  rw [sumFin_congr hi]
  calc
    sumFin (fun i => (if Member i A then (1 : K) else 0)*((A.card : K)-1)) =
        ((A.card : K)-1)*sumFin (fun i => if Member i A then (1 : K) else 0) := by
      rw [sumFin_congr (fun _ => mul_comm _ _), sumFin_mul_left]
    _ = orderedCount (K := K) A.card := by rw [member_sum, orderedCount]; ring

/-- Counting all distinct ordered pairs. -/
theorem matrixSum_equidistant (a : K) :
    matrixSum (equidistant (n := n) a) = orderedCount (K := K) n*a := by
  unfold matrixSum equidistant
  have h (i : Fin n) : sumFin (fun j => if i = j then (0 : K) else a) =
      (n : K)*a-a := by rw [sum_diagonal_deleted, sum_const]
  rw [sumFin_congr h, sum_const, orderedCount]
  ring

/-- Exact normalization of every cluster vector. -/
theorem matrixSum_clusterVector (A : Finset (Fin n)) (a : K) :
    matrixSum (clusterVector A a) =
      (orderedCount (K := K) n-orderedCount (K := K) A.card)*a := by
  have he (i j : Fin n) : clusterVector A a i j =
      equidistant a i j-
        a*(if i = j then 0 else if Member i A ∧ Member j A then (1 : K) else 0) := by
    unfold clusterVector equidistant
    by_cases h : i = j
    · simp only [if_pos h, mul_zero, sub_self]
    · simp only [if_neg h]
      by_cases hm : Member i A ∧ Member j A
      · simp only [if_pos hm, mul_one, sub_self]
      · simp only [if_neg hm, mul_zero, sub_zero]
  unfold matrixSum at *
  rw [sumFin_congr (fun i => sumFin_congr (he i))]
  rw [sumFin_congr (fun i => sum_sub _ _), sum_sub]
  rw [sumFin_congr (fun i => sumFin_mul_left a _), sumFin_mul_left]
  change matrixSum (equidistant a) - a*matrixSum (fun i j =>
    if i = j then 0 else if Member i A ∧ Member j A then (1 : K) else 0) = _
  rw [matrixSum_equidistant, sum_inside_ordered]
  ring

/-- The actual squared-radius formula before reciprocal simplification. -/
theorem cluster_radius_polynomial (A : Finset (Fin n)) (a b : K) :
    matrixSquaredDistance (clusterVector A a) (equidistant b) =
      orderedCount (K := K) A.card*b^2 +
      (orderedCount (K := K) n-orderedCount (K := K) A.card)*(a-b)^2 := by
  have he (i j : Fin n) :
      (clusterVector A a i j-equidistant b i j)^2 =
      equidistant ((a-b)^2) i j+
        (b^2-(a-b)^2)*(if i=j then 0 else
          if Member i A ∧ Member j A then (1 : K) else 0) := by
    unfold clusterVector equidistant
    by_cases h : i=j
    · simp only [if_pos h, sub_self, zero_pow (by decide : (2 : ℕ) ≠ 0), mul_zero, add_zero]
    · simp only [if_neg h]
      by_cases hm : Member i A ∧ Member j A
      · simp only [if_pos hm, mul_one]; ring
      · simp only [if_neg hm, mul_zero, add_zero]
  unfold matrixSquaredDistance
  rw [sumFin_congr (fun i => sumFin_congr (he i))]
  rw [sumFin_congr (fun i => sumFin_add _ _), sumFin_add]
  rw [sumFin_congr (fun i => sumFin_mul_left (b^2-(a-b)^2) _), sumFin_mul_left]
  change matrixSum (equidistant ((a-b)^2))+
    (b^2-(a-b)^2)*matrixSum (fun i j => if i=j then 0 else
      if Member i A ∧ Member j A then (1 : K) else 0) = _
  rw [matrixSum_equidistant, sum_inside_ordered]
  ring

/-- Reciprocal cancellation gives the radius without field division. -/
theorem cluster_radius_normalized (A : Finset (Fin n)) (a b : K)
    (ha : (orderedCount (K := K) n-orderedCount (K := K) A.card)*a = 1)
    (hb : orderedCount (K := K) n*b = 1) :
    matrixSquaredDistance (clusterVector A a) (equidistant b) =
      orderedCount (K := K) A.card*a*b := by
  rw [cluster_radius_polynomial]
  let N := orderedCount (K := K) n
  let m := orderedCount (K := K) A.card
  change m*b^2+(N-m)*(a-b)^2 = m*a*b
  change (N-m)*a = 1 at ha
  change N*b = 1 at hb
  calc
    m*b^2+(N-m)*(a-b)^2 =
        ((N-m)*a)*a-2*((N-m)*a)*b+(N*b)*b := by ring
    _ = a-b := by rw [ha,hb]; ring
    _ = a*(N*b)-((N-m)*a)*b := by rw [ha,hb]; ring
    _ = m*a*b := by ring


/-- The ordered-pair count is twice the unordered-pair count. -/
theorem orderedCount_choose (m : ℕ) :
    orderedCount (K := K) m = 2*(m.choose 2 : K) := by
  induction m with
  | zero => simp only [orderedCount, Nat.cast_zero, zero_mul, Nat.choose_zero_succ, mul_zero]
  | succ m ih =>
    have hc : (m+1).choose 2 = m+m.choose 2 := by
      rw [show (2 : ℕ)=1+1 from rfl, Nat.choose_succ_succ', Nat.choose_one_right]
    rw [hc,Nat.cast_add]
    unfold orderedCount at *
    rw [Nat.cast_add,Nat.cast_one]
    calc
      ((m : K)+1)*((m : K)+1-1) = (m : K)*((m : K)-1)+2*(m : K) := by ring
      _ = 2*(m.choose 2 : K)+2*(m : K) := by rw [ih]
      _ = _ := by ring

/-- The normalization computation for any common coordinate sum. -/
theorem cluster_radius_scaled (A : Finset (Fin n)) (a b L : K)
    (ha : (orderedCount (K := K) n-orderedCount (K := K) A.card)*a = L)
    (hb : orderedCount (K := K) n*b = L) :
    matrixSquaredDistance (clusterVector A a) (equidistant b) =
      orderedCount (K := K) A.card*a*b := by
  rw [cluster_radius_polynomial]
  let N := orderedCount (K := K) n
  let m := orderedCount (K := K) A.card
  change m*b^2+(N-m)*(a-b)^2 = m*a*b
  change (N-m)*a = L at ha
  change N*b = L at hb
  calc
    m*b^2+(N-m)*(a-b)^2 =
        ((N-m)*a)*a-2*((N-m)*a)*b+(N*b)*b := by ring
    _ = L*(a-b) := by rw [ha,hb]; ring
    _ = a*(N*b)-((N-m)*a)*b := by rw [ha,hb]; ring
    _ = m*a*b := by ring

end FiniteSums

section NativeUltrametrics

abbrev C := CutReal

/-- Strong triangle inequalities are written as the equivalent disjunction,
so their definition does not need a choice-dependent maximum operation. -/
def IsUltrametric (d : Matrix C n) : Prop :=
  (∀ i, d i i = 0) ∧ (∀ i j, d i j = d j i) ∧
  (∀ i j, 0 ≤ d i j) ∧
  (∀ i j k, d i j ≤ d i k ∨ d i j ≤ d j k)

/-- The actual relabeling of a symmetric distance matrix. -/
def relabel (σ : Equiv.Perm (Fin n)) (d : Matrix C n) : Matrix C n :=
  fun i j => d (σ.symm i) (σ.symm j)

theorem relabel_isUltrametric (σ : Equiv.Perm (Fin n)) {d : Matrix C n}
    (hd : IsUltrametric d) : IsUltrametric (relabel σ d) :=
  ⟨fun i => hd.1 _,fun i j => hd.2.1 _ _,fun i j => hd.2.2.1 _ _,
    fun i j k => hd.2.2.2 _ _ _⟩

theorem relabel_inverse (σ : Equiv.Perm (Fin n)) (d : Matrix C n) :
    relabel σ.symm (relabel σ d) = d := by
  funext i j
  change d (σ.symm (σ i)) (σ.symm (σ j)) = d i j
  rw [Equiv.symm_apply_apply,Equiv.symm_apply_apply]

theorem relabel_preserves_matrixSum (σ : Equiv.Perm (Fin n)) (d : Matrix C n) :
    matrixSum (relabel σ d) = matrixSum d := by
  unfold matrixSum relabel
  rw [sumFin_congr (fun i => sumFin_permutation σ.symm (d (σ.symm i)))]
  exact sumFin_permutation σ.symm (fun i => sumFin (d i))

theorem relabel_preserves_matrixSquaredDistance (σ : Equiv.Perm (Fin n))
    (d e : Matrix C n) :
    matrixSquaredDistance (relabel σ d) (relabel σ e) = matrixSquaredDistance d e := by
  unfold matrixSquaredDistance relabel
  rw [sumFin_congr (fun i => sumFin_permutation σ.symm (fun j => (d (σ.symm i) j-e (σ.symm i) j)^2))]
  exact sumFin_permutation σ.symm (fun i => sumFin (fun j => (d i j-e i j)^2))

/-- Every nonnegative cluster level gives an actual ultrametric. -/
theorem clusterVector_isUltrametric (A : Finset (Fin n)) (a : C) (ha : 0 ≤ a) :
    IsUltrametric (clusterVector A a) := by
  refine ⟨?_,?_,?_,?_⟩
  · intro i
    exact if_pos rfl
  · intro i j
    unfold clusterVector
    by_cases h : i=j
    · subst j; rfl
    · rw [if_neg h,if_neg (Ne.symm h)]
      by_cases hm : Member i A ∧ Member j A
      · rw [if_pos hm,if_pos ⟨hm.2,hm.1⟩]
      · rw [if_neg hm,if_neg (fun h => hm ⟨h.2,h.1⟩)]
  · intro i j
    unfold clusterVector
    split_ifs
    · exact le_rfl
    · exact le_rfl
    · exact ha
  · intro i j k
    by_cases hij : i=j
    · subst j
      left
      unfold clusterVector
      rw [if_pos rfl]
      split_ifs
      · exact le_rfl
      · exact le_rfl
      · exact ha
    by_cases hik : i=k
    · subst k
      right
      have he : clusterVector A a i j = clusterVector A a j i := by
        unfold clusterVector
        rw [if_neg hij,if_neg (Ne.symm hij)]
        by_cases hm : Member i A ∧ Member j A
        · rw [if_pos hm,if_pos ⟨hm.2,hm.1⟩]
        · rw [if_neg hm,if_neg (fun h => hm ⟨h.2,h.1⟩)]
      exact he.le
    by_cases hjk : j=k
    · subst k
      left
      exact le_rfl
    unfold clusterVector
    rw [if_neg hij,if_neg hik,if_neg hjk]
    by_cases hm : Member i A ∧ Member j A
    · rw [if_pos hm]
      left
      split_ifs
      · exact le_rfl
      · exact ha
    · rw [if_neg hm]
      by_cases hi : Member i A
      · have hj : ¬ Member j A := fun hj => hm ⟨hi,hj⟩
        right
        rw [if_neg (fun h => hj h.1)]
      · left
        rw [if_neg (fun h => hi h.1)]


open BracketedReal

private abbrev Q := ConstructiveRational

private local instance (priority := 2500) : Nontrivial Q := IsStrictOrderedRing.toNontrivial

/-- A fixed rational formula for the reciprocal of a positive natural number. -/
def reciprocalNat (m : ℕ) : C := ofBase (natReciprocal (m-1))

theorem reciprocalNat_nonnegative (m : ℕ) : 0 ≤ reciprocalNat m :=
  ofBase_le_iff.mpr (natReciprocal_pos (m-1)).le

theorem reciprocalNat_inverse (m : ℕ) (hm : 0 < m) :
    (m : C)*reciprocalNat m = 1 := by
  have he : m-1+1=m := Nat.sub_add_cancel hm
  have hq : (m : Q)*natReciprocal (m-1) = 1 := by
    rw [mul_comm,← he]
    exact natReciprocal_mul_cast (m-1)
  have hc : ofBase (m : Q) = (m : C) :=
    map_natCast (show Q →+* C from ofBaseRingHom) m
  change (m : C)*ofBase (natReciprocal (m-1)) = 1
  rw [← hc,← ofBase_mul,hq]
  rfl

private theorem choose_two_succ (m : ℕ) : (m+1).choose 2 = m+m.choose 2 := by
  rw [show (2 : ℕ)=1+1 from rfl,Nat.choose_succ_succ',Nat.choose_one_right]

private theorem choose_two_strict {k m : ℕ} (hk : 1 ≤ k) (hkm : k<m) :
    k.choose 2 < m.choose 2 := by
  induction m with
  | zero => omega
  | succ m ih =>
    rw [choose_two_succ]
    rcases Nat.lt_succ_iff_lt_or_eq.mp hkm with h | h
    · have hh := ih h
      omega
    · subst k
      omega

private theorem cluster_gap_positive {A : Finset (Fin n)} (hA : IsCl A) :
    0 < n.choose 2-A.card.choose 2 :=
  Nat.sub_pos_of_lt (choose_two_strict (by have := hA.1; omega) hA.2)

/-- The actual manuscript cluster point, in symmetric matrix coordinates. -/
def normalizedCluster (A : Finset (Fin n)) : Matrix C n :=
  clusterVector A (reciprocalNat (n.choose 2-A.card.choose 2))

/-- The actual equidistant point in the projective hyperplane. -/
def normalizedEquidistant (n : ℕ) : Matrix C n := equidistant (reciprocalNat (n.choose 2))

/-- Ordered-pair matrix sums are twice the sum over unordered pairs. -/
def projectiveSlice (n : ℕ) : Set (Matrix C n) := {d | matrixSum d = 2}

/-- The unordered-coordinate Euclidean quadratic form, in matrix notation. -/
def squaredRadius (d : Matrix C n) : C :=
  reciprocalNat 2*matrixSquaredDistance d (normalizedEquidistant n)

private theorem gap_inverse {A : Finset (Fin n)} (hA : IsCl A) :
    ((n.choose 2 : C)-(A.card.choose 2 : C))*
      reciprocalNat (n.choose 2-A.card.choose 2) = 1 := by
  have hc : (A.card.choose 2 : C)+((n.choose 2-A.card.choose 2 : ℕ) : C) =
      (n.choose 2 : C) := by
    rw [← Nat.cast_add,Nat.add_sub_of_le (Nat.le_of_lt
      (choose_two_strict (by have := hA.1; omega) hA.2))]
  have he : (n.choose 2 : C)-(A.card.choose 2 : C) =
      ((n.choose 2-A.card.choose 2 : ℕ) : C) := by
    rw [← hc]
    ring
  rw [he]
  exact reciprocalNat_inverse _ (cluster_gap_positive hA)

/-- Every proper cluster point satisfies the literal ultrametric inequalities
and the actual projective normalization. -/
theorem normalizedCluster_mem {A : Finset (Fin n)} (hA : IsCl A) :
    IsUltrametric (normalizedCluster A) ∧ normalizedCluster A ∈ projectiveSlice n := by
  refine ⟨clusterVector_isUltrametric _ _ (reciprocalNat_nonnegative _),?_⟩
  change matrixSum (clusterVector A _) = 2
  rw [matrixSum_clusterVector,orderedCount_choose,orderedCount_choose]
  calc
    (2*(n.choose 2 : C)-2*(A.card.choose 2 : C))*
        reciprocalNat (n.choose 2-A.card.choose 2) =
        2*(((n.choose 2 : C)-(A.card.choose 2 : C))*
          reciprocalNat (n.choose 2-A.card.choose 2)) := by ring
    _ = 2 := by rw [gap_inverse hA,mul_one]

/-- The manuscript radius formula, with every reciprocal explicitly constructed. -/
theorem normalizedCluster_radius {A : Finset (Fin n)} (hn : 2 ≤ n) (hA : IsCl A) :
    squaredRadius (normalizedCluster A) =
      (A.card.choose 2 : C)*reciprocalNat (n.choose 2)*
        reciprocalNat (n.choose 2-A.card.choose 2) := by
  have hN := reciprocalNat_inverse (n.choose 2) (Nat.choose_pos hn)
  have hG := gap_inverse hA
  have hm : (orderedCount (K := C) n-orderedCount (K := C) A.card)*
      reciprocalNat (n.choose 2-A.card.choose 2) = 2 := by
    rw [orderedCount_choose,orderedCount_choose]
    calc
      (2*(n.choose 2 : C)-2*(A.card.choose 2 : C))*reciprocalNat (n.choose 2-A.card.choose 2) =
        2*(((n.choose 2 : C)-(A.card.choose 2 : C))*reciprocalNat (n.choose 2-A.card.choose 2)) := by ring
      _ = 2 := by rw [hG,mul_one]
  have ht : orderedCount (K := C) n*reciprocalNat (n.choose 2) = 2 := by
    rw [orderedCount_choose,mul_assoc,hN,mul_one]
  unfold squaredRadius normalizedCluster normalizedEquidistant
  rw [cluster_radius_scaled A _ _ 2 hm ht,orderedCount_choose]
  have hhalf := reciprocalNat_inverse 2 (by decide)
  rw [Nat.cast_ofNat] at hhalf
  calc
    reciprocalNat 2*(2*(A.card.choose 2 : C)*
      reciprocalNat (n.choose 2-A.card.choose 2)*reciprocalNat (n.choose 2)) =
      (2*reciprocalNat 2)*((A.card.choose 2 : C)*reciprocalNat (n.choose 2)*
        reciprocalNat (n.choose 2-A.card.choose 2)) := by ring
    _ = _ := by rw [hhalf,one_mul]

private theorem nativeNatCast_injective {a b : ℕ} (h : (a : C)=(b : C)) : a=b := by
  have he : ofBase (a : Q)=ofBase (b : Q) := by
    simpa only [← ofBaseRingHom_apply,map_natCast] using h
  have hq := ofBase_injective he
  have hn (m : ℕ) : (0 : Q) ≤ m := by
    induction m with
    | zero => rw [Nat.cast_zero]
    | succ m ih => rw [Nat.cast_succ]; exact _root_.add_nonneg ih zero_le_one
  have hl {i j : ℕ} (hij : i<j) : (i : Q)<j := by
    obtain ⟨r,hr⟩ := Nat.exists_eq_add_of_le hij
    rw [hr,Nat.cast_add,Nat.cast_succ]
    exact (lt_add_of_pos_right _ zero_lt_one).trans_le (le_add_of_nonneg_right (hn r))
  rcases Nat.lt_trichotomy a b with hab | hab | hab
  · exact ((hl hab).ne hq).elim
  · exact hab
  · exact ((hl hab).ne hq.symm).elim

/-- Equality of the actual squared radii forces equality of cluster cardinalities.
No radius-discrimination hypothesis is supplied. -/
theorem normalizedCluster_radius_cardinality {A B : Finset (Fin n)}
    (hn : 2 ≤ n) (hA : IsCl A) (hB : IsCl B)
    (h : squaredRadius (normalizedCluster A)=squaredRadius (normalizedCluster B)) :
    A.card=B.card := by
  rw [normalizedCluster_radius hn hA,normalizedCluster_radius hn hB] at h
  let N : C := (n.choose 2 : C)
  let m : C := (A.card.choose 2 : C)
  let k : C := (B.card.choose 2 : C)
  let a := reciprocalNat (n.choose 2-A.card.choose 2)
  let b := reciprocalNat (n.choose 2-B.card.choose 2)
  let z := reciprocalNat (n.choose 2)
  have ha : (N-m)*a=1 := gap_inverse hA
  have hb : (N-k)*b=1 := gap_inverse hB
  have hz : N*z=1 := reciprocalNat_inverse _ (Nat.choose_pos hn)
  change m*z*a=k*z*b at h
  have hh : m*(N-k)=k*(N-m) := by
    have H := congrArg (fun w : C => N*(N-m)*(N-k)*w) h
    have ea : N*(N-m)*(N-k)*(m*z*a) = m*(N-k) := by
      calc
        _ = m*(N-k)*(N*z)*((N-m)*a) := by ring
        _ = _ := by rw [hz,ha,mul_one,mul_one]
    have eb : N*(N-m)*(N-k)*(k*z*b) = k*(N-m) := by
      calc
        _ = k*(N-m)*(N*z)*((N-k)*b) := by ring
        _ = _ := by rw [hz,hb,mul_one,mul_one]
    rw [ea,eb] at H
    exact H
  have he : m=k := by
    have H := congrArg (fun w : C => z*w+z*m*k) hh
    calc
      m = (N*z)*m := by rw [hz,one_mul]
      _ = z*(m*(N-k))+z*m*k := by ring
      _ = z*(k*(N-m))+z*m*k := H
      _ = (N*z)*k := by ring
      _ = k := by rw [hz,one_mul]
  have hc : A.card.choose 2=B.card.choose 2 := nativeNatCast_injective he
  rcases Nat.lt_trichotomy A.card B.card with hab | hab | hab
  · exact ((choose_two_strict (by have := hA.1; omega) hab).ne hc).elim
  · exact hab
  · exact ((choose_two_strict (by have := hB.1; omega) hab).ne hc.symm).elim

end NativeUltrametrics
end PhiMeans.ChoiceFree.TreeClusterGeometry
