module

public import PHI1ACFree.Native.ChoiceFreePHI1TreeClusterGeometry
@[expose] public section

/-! # The genuine cluster directions at the equidistant point

Any two different proper nonsingleton clusters give linearly independent
centered directions. The proof uses the actual zero patterns of the vectors;
no ray-injectivity or linear-independence hypothesis is supplied.
-/

namespace PhiMeans.ChoiceFree.TreeClusterGeometry

open TreeClusters BracketedReal

variable {n : ℕ}

private instance memberDecision (i : Fin n) (A : Finset (Fin n)) :
    Decidable (Member i A) := inferInstanceAs (Decidable (i ∈ A.val))

private abbrev Q := ConstructiveRational
private local instance (priority := 2500) : Nontrivial Q := IsStrictOrderedRing.toNontrivial

private theorem cut_one_ne_zero : (1 : C) ≠ 0 := by
  intro h
  have hh : ofBase (1 : Q) = ofBase (0 : Q) := h
  exact one_ne_zero (ofBase_injective hh)

/-- A proper nonsingleton cluster has two displayed different members. -/
theorem cluster_two_members {A : Finset (Fin n)} (hA : 2 ≤ A.card) :
    ∃ i j : Fin n, i ≠ j ∧ Member i A ∧ Member j A := by
  rcases A with ⟨s,hs⟩
  revert hs hA
  refine Quotient.inductionOn s ?_
  intro l hs hA
  cases l with
  | nil => exact (Nat.not_succ_le_zero 1 hA).elim
  | cons i l =>
    cases l with
    | nil => exact (Nat.not_succ_le_self 1 hA).elim
    | cons j l =>
      have hn := List.nodup_cons.mp hs
      refine ⟨i,j,?_,List.mem_cons_self,List.mem_cons_of_mem i List.mem_cons_self⟩
      intro he
      exact hn.1 (he ▸ List.mem_cons_self)

private theorem list_all_or_counterexample {α : Type*} (p : α → Prop) [DecidablePred p]
    (l : List α) :
    (∀ a, a ∈ l → p a) ∨ ∃ a, a ∈ l ∧ ¬ p a := by
  induction l with
  | nil => exact Or.inl (fun _ h => nomatch h)
  | cons a l ih =>
    by_cases ha : p a
    · rcases ih with h | ⟨b,hb,hp⟩
      · left
        intro b hb
        rcases List.mem_cons.mp hb with he | hb
        · exact he.symm ▸ ha
        · exact h b hb
      · exact Or.inr ⟨b,List.Mem.tail _ hb,hp⟩
    · exact Or.inr ⟨a,List.Mem.head _,ha⟩

private theorem sum_const_q (a : Q) (m : ℕ) :
    sumFin (fun _ : Fin m => a) = (m : Q)*a := by
  induction m with
  | zero => rw [Nat.cast_zero]; exact (zero_mul a).symm
  | succ m ih =>
    change a+sumFin (fun _ : Fin m => a)=(↑(m+1) : Q)*a
    rw [ih,Nat.cast_succ]; ring

private theorem cast_lt_q {i j : ℕ} (hij : i<j) : (i : Q)<j := by
  have hn (m : ℕ) : (0 : Q) ≤ m := by
    induction m with
    | zero => rw [Nat.cast_zero]
    | succ m ih => rw [Nat.cast_succ]; exact _root_.add_nonneg ih zero_le_one
  obtain ⟨r,hr⟩ := Nat.exists_eq_add_of_le hij
  rw [hr,Nat.cast_add,Nat.cast_succ]
  exact (lt_add_of_pos_right _ zero_lt_one).trans_le (le_add_of_nonneg_right (hn r))

/-- A proper cluster has an actual outside leaf, obtained by finite search. -/
theorem cluster_outside {A : Finset (Fin n)} (hA : A.card<n) :
    ∃ i : Fin n, ¬ Member i A := by
  rcases list_all_or_counterexample (fun i => Member i A) (List.finRange n) with h | h
  · have hh (i : Fin n) := h i (List.mem_finRange i)
    have he := member_sum (K := Q) A
    have hf : (fun i : Fin n => if Member i A then (1 : Q) else 0) = fun _ => 1 :=
      funext (fun i => if_pos (hh i))
    simp only [hh,ite_true] at he
    rw [sum_const_q,mul_one] at he
    exact ((cast_lt_q hA).ne he.symm).elim
  · obtain ⟨i,_,hi⟩ := h
    exact ⟨i,hi⟩

private theorem native_list_filter_ne_self {α : Type*} [DecidableEq α]
    (a : α) : ∀ {s : List α}, a ∉ s →
      s.filter (fun x => decide (x ≠ a)) = s := by
  intro s
  induction s with
  | nil => exact fun _ => rfl
  | cons b s ih =>
    intro hn
    have hb : b ≠ a := by
      intro he
      exact hn (List.mem_cons.mpr (Or.inl he.symm))
    have ht : a ∉ s := fun ha => hn (List.mem_cons_of_mem b ha)
    rw [List.filter_cons_of_pos (p := fun x => decide (x ≠ a))
      (a := b) (decide_eq_true hb), ih ht]

private theorem native_list_mem_filter_ne {α : Type*} [DecidableEq α]
    (a x : α) (s : List α) :
    x ∈ s.filter (fun y => decide (y ≠ a)) ↔ x ∈ s ∧ x ≠ a := by
  constructor
  · intro hx
    have h := List.mem_filter.mp hx
    exact ⟨h.1, of_decide_eq_true h.2⟩
  · intro hx
    exact List.mem_filter.mpr ⟨hx.1, decide_eq_true hx.2⟩

private theorem native_list_perm_filter_ne {α : Type*} [DecidableEq α]
    (a : α) : ∀ {s : List α}, s.Nodup → a ∈ s →
      s.Perm (a :: s.filter (fun x => decide (x ≠ a))) := by
  intro s
  induction s with
  | nil => intro _ ha; cases ha
  | cons b s ih =>
    intro hs ha
    have hparts := List.nodup_cons.mp hs
    by_cases hba : b = a
    · subst b
      have hfalse : ¬ (decide (a ≠ a) = true) := by
        intro h
        exact (of_decide_eq_true h) rfl
      rw [List.filter_cons_of_neg (p := fun x => decide (x ≠ a))
        (a := a) hfalse, native_list_filter_ne_self a hparts.1]
    · have ha' : a ∈ s := by
        rcases List.mem_cons.mp ha with he | he
        · exact (hba he.symm).elim
        · exact he
      rw [List.filter_cons_of_pos (p := fun x => decide (x ≠ a))
        (a := b) (decide_eq_true hba)]
      exact (List.Perm.cons b (ih hparts.2 ha')).trans (List.Perm.swap a b _)

private theorem native_list_ext {α : Type*} [DecidableEq α] :
    ∀ {s t : List α}, s.Nodup → t.Nodup →
      (∀ a, a ∈ s ↔ a ∈ t) → s.Perm t := by
  intro s
  induction s with
  | nil =>
    intro t _ _ h
    cases t with
    | nil => exact List.Perm.nil
    | cons a t => exact (List.not_mem_nil ((h a).mpr List.mem_cons_self)).elim
  | cons a s ih =>
    intro t hs ht h
    have hs' := List.nodup_cons.mp hs
    have ha : a ∈ t := (h a).mp List.mem_cons_self
    have ht' : (t.filter (fun x => decide (x ≠ a))).Nodup :=
      List.Pairwise.filter (fun x => decide (x ≠ a)) ht
    have hp : s.Perm (t.filter (fun x => decide (x ≠ a))) := by
      apply ih hs'.2 ht'
      intro x
      constructor
      · intro hx
        apply (native_list_mem_filter_ne a x t).mpr
        refine ⟨(h x).mp (List.mem_cons_of_mem a hx), ?_⟩
        intro he
        exact hs'.1 (he ▸ hx)
      · intro hx
        have hx' := (native_list_mem_filter_ne a x t).mp hx
        rcases List.mem_cons.mp ((h x).mpr hx'.1) with he | he
        · exact (hx'.2 he).elim
        · exact he
    exact (List.Perm.cons a hp).trans (native_list_perm_filter_ne a ht ha).symm

private theorem raw_multiset_ext {α : Type*} [DecidableEq α] (s t : Multiset α) :
    s.Nodup → t.Nodup → (∀ a, a ∈ s ↔ a ∈ t) → s = t := by
  refine Quotient.inductionOn₂ s t ?_
  intro l m hl hm h
  exact Quotient.sound (native_list_ext hl hm h)

private theorem native_set_ext {A B : Finset (Fin n)}
    (h : ∀ i, Member i A ↔ Member i B) : A = B :=
  Finset.eq_of_veq (raw_multiset_ext A.val B.val A.nodup B.nodup h)

/-- Equality of finite clusters is decided by explicit membership enumeration. -/
theorem cluster_eq_or_ne (A B : Finset (Fin n)) : A=B ∨ A≠B := by
  rcases list_all_or_counterexample (fun i => Member i A ↔ Member i B) (List.finRange n) with hall | hbad
  · exact Or.inl (native_set_ext (fun i => hall i (List.mem_finRange i)))
  · right
    intro he
    obtain ⟨i,_,hi⟩ := hbad
    exact hi (he ▸ Iff.rfl)

/-- Different clusters have a displayed membership discrepancy. -/
theorem cluster_difference {A B : Finset (Fin n)} (h : A≠B) :
    (∃ i, Member i A ∧ ¬ Member i B) ∨ (∃ i, Member i B ∧ ¬ Member i A) := by
  rcases list_all_or_counterexample (fun i => Member i A ↔ Member i B) (List.finRange n) with hall | hbad
  · exact (h (native_set_ext (fun i => hall i (List.mem_finRange i)))).elim
  · obtain ⟨i,_,hi⟩ := hbad
    by_cases hia : Member i A
    · by_cases hib : Member i B
      · exact (hi ⟨fun _ => hib,fun _ => hia⟩).elim
      · exact Or.inl ⟨i,hia,hib⟩
    · by_cases hib : Member i B
      · exact Or.inr ⟨i,hib,hia⟩
      · exact (hi ⟨fun h => (hia h).elim,fun h => (hib h).elim⟩).elim

/-- A pair of different leaves lying outside both cluster interiors. -/
theorem clusters_common_external_pair {A B : Finset (Fin n)}
    (hA : IsCl A) (hB : IsCl B) :
    ∃ i j : Fin n, i≠j ∧ ¬ (Member i A ∧ Member j A) ∧
      ¬ (Member i B ∧ Member j B) := by
  obtain ⟨i,hi⟩ := cluster_outside hA.2
  obtain ⟨j,hj⟩ := cluster_outside hB.2
  by_cases hij : i=j
  · subst j
    obtain ⟨a,b,hab,ha,hb⟩ := cluster_two_members hA.1
    by_cases hia : i=a
    · subst a
      exact (hi ha).elim
    · exact ⟨i,a,hia,fun h => hi h.1,fun h => hj h.1⟩
  · exact ⟨i,j,hij,fun h => hi h.1,fun h => hj h.2⟩

/-- Any marked leaf in a nonsingleton cluster has a different marked partner. -/
theorem cluster_partner {A : Finset (Fin n)} (hA : 2 ≤ A.card)
    (i : Fin n) : ∃ j, j≠i ∧ Member j A := by
  obtain ⟨a,b,hab,ha,hb⟩ := cluster_two_members hA
  by_cases h : a=i
  · subst a
    exact ⟨b,Ne.symm hab,hb⟩
  · exact ⟨a,h,ha⟩

private theorem choose_two_strict {k m : ℕ} (hk : 1 ≤ k) (hkm : k<m) :
    k.choose 2 < m.choose 2 := by
  induction m with
  | zero => omega
  | succ m ih =>
    have hc : (m+1).choose 2=m+m.choose 2 := by
      rw [show (2 : ℕ)=1+1 from rfl,Nat.choose_succ_succ',Nat.choose_one_right]
    rw [hc]
    rcases Nat.lt_succ_iff_lt_or_eq.mp hkm with h | h
    · have hh := ih h; omega
    · subst k; omega

private theorem cluster_level_inverse {A : Finset (Fin n)} (hA : IsCl A) :
    ((n.choose 2-A.card.choose 2 : ℕ) : C)*
      reciprocalNat (n.choose 2-A.card.choose 2)=1 :=
  reciprocalNat_inverse _ (Nat.sub_pos_of_lt
    (choose_two_strict (by have := hA.1; omega) hA.2))

/-- The actual centered cluster direction at the equidistant point. -/
def clusterDirection (A : Finset (Fin n)) : Matrix C n :=
  fun i j => normalizedCluster A i j-normalizedEquidistant n i j

private theorem direction_external {A : Finset (Fin n)} {i j : Fin n}
    (hij : i≠j) (hA : ¬ (Member i A ∧ Member j A)) :
    clusterDirection A i j = reciprocalNat (n.choose 2-A.card.choose 2)-reciprocalNat (n.choose 2) := by
  unfold clusterDirection normalizedCluster normalizedEquidistant clusterVector equidistant
  simp only [if_neg hij,if_neg hA]

private theorem direction_internal {A : Finset (Fin n)} {i j : Fin n}
    (hij : i≠j) (hi : Member i A) (hj : Member j A) :
    clusterDirection A i j = -reciprocalNat (n.choose 2) := by
  unfold clusterDirection normalizedCluster normalizedEquidistant clusterVector equidistant
  simp only [if_neg hij,if_pos (show Member i A ∧ Member j A from ⟨hi,hj⟩),zero_sub]

/-- No proper cluster direction vanishes. -/
theorem clusterDirection_nonzero {A : Finset (Fin n)} (hA : IsCl A) :
    clusterDirection A ≠ 0 := by
  intro h
  obtain ⟨i,j,hij,hi,hj⟩ := cluster_two_members hA.1
  have he := congrFun (congrFun h i) j
  change clusterDirection A i j=0 at he
  rw [direction_internal hij hi hj] at he
  have hz : reciprocalNat (n.choose 2)=0 := neg_eq_zero.mp he
  have hh := reciprocalNat_inverse (n.choose 2) (Nat.choose_pos (by have := hA.1; have := hA.2; omega))
  rw [hz,mul_zero] at hh
  exact cut_one_ne_zero hh.symm

private theorem direction_cancel_right {A : Finset (Fin n)} (hA : IsCl A) (t : C)
    (h : ∀ i j, t*clusterDirection A i j=0) : t=0 := by
  obtain ⟨i,j,hij,hi,hj⟩ := cluster_two_members hA.1
  have he := h i j
  rw [direction_internal hij hi hj] at he
  have hn := reciprocalNat_inverse (n.choose 2) (Nat.choose_pos (by have := hA.1; have := hA.2; omega))
  have he' := congrArg (fun w : C => -((n.choose 2 : C)*w)) he
  calc
    t = ((n.choose 2 : C)*reciprocalNat (n.choose 2))*t := by rw [hn,one_mul]
    _ = -((n.choose 2 : C)*(t*(-reciprocalNat (n.choose 2)))) := by ring
    _ = 0 := by rw [he,mul_zero,neg_zero]


/-- Scalar cancellation along a genuine cluster direction. -/
theorem clusterDirection_scalar_cancel {A : Finset (Fin n)} (hA : IsCl A) (t : C)
    (h : ∀ i j, t*clusterDirection A i j=0) : t=0 :=
  direction_cancel_right hA t h

private theorem direction_discrepancy_cancel {A B : Finset (Fin n)}
    (hA : IsCl A) (hB : IsCl B) (t u : C)
    (h : ∀ i j, t*clusterDirection A i j=u*clusterDirection B i j)
    (hi : ∃ i, Member i A ∧ ¬ Member i B) : t=0 ∧ u=0 := by
  obtain ⟨i,hiA,hiB⟩ := hi
  obtain ⟨j,hji,hj⟩ := cluster_partner hA.1 i
  obtain ⟨r,s,hrs,hrA,hrB⟩ := clusters_common_external_pair hA hB
  have h1 := h i j
  have h2 := h r s
  rw [direction_internal (Ne.symm hji) hiA hj,
    direction_external (Ne.symm hji) (fun h => hiB h.1)] at h1
  rw [direction_external hrs hrA,direction_external hrs hrB] at h2
  have hz : t*reciprocalNat (n.choose 2-A.card.choose 2)=0 := by
    calc
      _ = t*(reciprocalNat (n.choose 2-A.card.choose 2)-reciprocalNat (n.choose 2))-
        t*(-reciprocalNat (n.choose 2)) := by ring
      _ = 0 := by rw [h1,h2,sub_self]
  have ht : t=0 := by
    have hc := cluster_level_inverse hA
    calc
      t = t*(((n.choose 2-A.card.choose 2 : ℕ) : C)*
        reciprocalNat (n.choose 2-A.card.choose 2)) := by rw [hc,mul_one]
      _ = ((n.choose 2-A.card.choose 2 : ℕ) : C)*
        (t*reciprocalNat (n.choose 2-A.card.choose 2)) := by ring
      _ = 0 := by rw [hz,mul_zero]
  refine ⟨ht,direction_cancel_right hB u ?_⟩
  intro a b
  rw [← h a b,ht,zero_mul]

/-- Every pair of distinct proper cluster directions is linearly independent.
This is the geometric fact needed to recognize the one-cluster cells. -/
theorem clusterDirections_independent {A B : Finset (Fin n)}
    (hA : IsCl A) (hB : IsCl B) (hAB : A≠B) (t u : C)
    (h : ∀ i j, t*clusterDirection A i j=u*clusterDirection B i j) :
    t=0 ∧ u=0 := by
  rcases cluster_difference hAB with ha | hb
  · exact direction_discrepancy_cancel hA hB t u h ha
  · have hh := direction_discrepancy_cancel hB hA u t (fun i j => (h i j).symm) hb
    exact ⟨hh.2,hh.1⟩

/-- Distinct proper cluster points are distinct as literal coordinate vectors. -/
theorem normalizedCluster_injective {A B : Finset (Fin n)}
    (hA : IsCl A) (hB : IsCl B) (h : normalizedCluster A=normalizedCluster B) : A=B := by
  rcases cluster_eq_or_ne A B with he | he
  · exact he
  · have hd : ∀ i j, (1 : C)*clusterDirection A i j=1*clusterDirection B i j := by
      intro i j
      rw [one_mul,one_mul]
      exact congrArg (fun d : Matrix C n => d i j-normalizedEquidistant n i j) h
    exact (cut_one_ne_zero (clusterDirections_independent hA hB he 1 1 hd).1).elim

end PhiMeans.ChoiceFree.TreeClusterGeometry
