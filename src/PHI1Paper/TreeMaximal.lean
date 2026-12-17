module

public import PHI1Paper.TreeDimension
public import PHI1Paper.MaximalHierarchyCriterion

@[expose] public section

/-! # Maximal hierarchies are binary

A family of pairwise nested or disjoint subsets of `n` leaves, each with at
least two members, that has fewer than `n-1` members admits a further such
subset compatible with all of them. Hence every maximal hierarchy of proper
clusters has exactly `n-2` members, which is the statement that the maximal
topology cells correspond to rooted binary trees.

The proof removes the first leaf, as in the counting module. If the reduced
family is not yet full, a new subset of the remaining leaves is found by
induction and the first leaf is added to it exactly when some listed set
containing that leaf lies inside it. If the reduced family is full, nothing
was lost in the reduction, and the smallest listed set containing the first
leaf, with that leaf removed, is new.

For the geometry, every point of the unit slice has its nonzero canonical
coordinates inside a hierarchy with exactly `n-2` clusters, and a point of
the slice is nonzero on precisely that hierarchy.
-/

namespace PHI1Paper.TreeMaximal

open PhiMeans.ChoiceFree PHI1ACFree
open MaskAlgebra ClusterHeights SourceCentering NormalizedCompletion
open ProperTreeCoordinates ProjectiveCoefficientRealization TreeRayPoints
open PHI1Paper.TreeClusterCount PHI1Paper.TreeDimension PHI1Paper.MaximalHierarchyCriterion

set_option autoImplicit false
local notation "C" => CutReal
private local instance : IsOrderedRing C := CutScalars.orderedRing
private instance maskEquality {n : ℕ} : DecidableEq (Mask n) := maskDecidableEq n

section Lists

variable {α : Type}

theorem all_of_filter_length (p : α → Bool) (l : List α)
    (h : l.length ≤ (l.filter p).length) : ∀ a ∈ l, p a = true := by
  intro a m
  cases ha : p a with
  | true => rfl
  | false =>
    have s := filter_split p l
    have z : (l.filter (fun a => !p a)).length = 0 := by omega
    have mem : a ∈ l.filter (fun a => !p a) := List.mem_filter.mpr ⟨m,by simp [ha]⟩
    rw [List.eq_nil_of_length_eq_zero z] at mem
    cases mem

/-- A list without repetitions is the range of an injective finite family. -/
theorem list_to_fin : ∀ l : List α, l.Nodup →
    ∃ p : Fin l.length → α, Function.Injective p ∧ (∀ j, p j ∈ l) ∧ ∀ a ∈ l, ∃ j, p j = a
  | [], _ => ⟨fun j => Fin.elim0 j,fun j => Fin.elim0 j,fun j => Fin.elim0 j,
      fun _ m => by cases m⟩
  | a :: l, h => by
    have hn := List.nodup_cons.mp h
    obtain ⟨p,inj,mem,sur⟩ := list_to_fin l hn.2
    refine ⟨fun j : Fin (l.length+1) => Fin.cases a p j,?_,?_,?_⟩
    · intro i j
      refine Fin.cases ?_ (fun i' => ?_) i
      · refine Fin.cases ?_ (fun j' => ?_) j
        · intro _; rfl
        · intro e
          simp only [Fin.cases_zero,Fin.cases_succ] at e
          exact absurd (e ▸ mem j') hn.1
      · refine Fin.cases ?_ (fun j' => ?_) j
        · intro e
          simp only [Fin.cases_zero,Fin.cases_succ] at e
          exact absurd (e ▸ mem i') hn.1
        · intro e
          simp only [Fin.cases_succ] at e
          exact congrArg Fin.succ (inj e)
    · intro j
      refine Fin.cases ?_ (fun j' => ?_) j
      · simp only [Fin.cases_zero]
        exact List.mem_cons.mpr (.inl rfl)
      · simp only [Fin.cases_succ]
        exact List.mem_cons.mpr (.inr (mem j'))
    · intro b hb
      rcases List.mem_cons.mp hb with e | mb
      · refine ⟨(0 : Fin (l.length+1)),?_⟩
        simp only [Fin.cases_zero]
        exact e.symm
      · obtain ⟨j,hj⟩ := sur b mb
        refine ⟨(j.succ : Fin (l.length+1)),?_⟩
        simp only [Fin.cases_succ]
        exact hj

/-- With excluded middle, a property of finitely many indices is listed. -/
theorem list_of_pred (em : ∀ P : Prop, P ∨ ¬P) : ∀ (m : ℕ) (P : Fin m → Prop),
    ∃ l : List (Fin m), l.Nodup ∧ ∀ i, i ∈ l ↔ P i
  | 0, _ => ⟨[],List.nodup_nil,fun i => Fin.elim0 i⟩
  | m+1, P => by
    obtain ⟨l,nd,sp⟩ := list_of_pred em m (fun j => P j.succ)
    have nd' : (l.map Fin.succ).Nodup :=
      nodup_map Fin.succ l nd (fun a _ b _ e => Fin.succ_inj.mp e)
    have notz : (0 : Fin (m+1)) ∉ l.map Fin.succ := by
      intro w
      obtain ⟨j,_,e⟩ := List.mem_map.mp w
      exact Fin.succ_ne_zero j e
    have ms : ∀ j : Fin m, j.succ ∈ l.map Fin.succ ↔ P j.succ := by
      intro j
      constructor
      · intro w
        obtain ⟨k,hk,e⟩ := List.mem_map.mp w
        rw [← e]; exact (sp k).mp hk
      · intro w
        exact List.mem_map.mpr ⟨j,(sp j).mpr w,rfl⟩
    rcases em (P 0) with z | z
    · refine ⟨0 :: l.map Fin.succ,List.nodup_cons.mpr ⟨notz,nd'⟩,fun i => ?_⟩
      refine Fin.cases ?_ (fun j => ?_) i
      · exact ⟨fun _ => z,fun _ => List.mem_cons.mpr (.inl rfl)⟩
      · constructor
        · intro w
          rcases List.mem_cons.mp w with e | w
          · exact absurd e (Fin.succ_ne_zero j)
          · exact (ms j).mp w
        · intro w
          exact List.mem_cons.mpr (.inr ((ms j).mpr w))
    · refine ⟨l.map Fin.succ,nd',fun i => ?_⟩
      refine Fin.cases ?_ (fun j => ?_) i
      · exact ⟨fun w => absurd w notz,fun w => absurd w z⟩
      · exact ms j

end Lists

section Masks

variable {n : ℕ}

theorem compat_symm {A B : Mask n} (h : Compat A B) : Compat B A := by
  rcases h with h | h | h
  · exact .inl (fun i x y => h i y x)
  · exact .inr (.inr h)
  · exact .inr (.inl h)

theorem disjoint_lift {a b : Bool} {X Y : Mask n} (h : Disjoint X Y)
    (ab : a = true → b = true → False) :
    ClusterHeights.Disjoint (n := n+1) (a,X) (b,Y) := by
  intro i
  refine Fin.cases ?_ (fun j => ?_) i
  · exact fun x y => ab x y
  · exact fun x y => h j x y

/-- A set with at most one member lies inside a given set or misses it. -/
theorem single_cases : ∀ {n : ℕ} {Y A : Mask n}, card Y ≤ 1 → Below Y A ∨ Disjoint A Y
  | 0, _, _, _ => .inl trivial
  | n+1, (y,Y), (a,A), h => by
    cases y
    · rw [card_false] at h
      rcases single_cases (Y := Y) (A := A) h with b | d
      · exact .inl ⟨fun f => Bool.noConfusion f,b⟩
      · exact .inr (disjoint_lift d (fun _ f => Bool.noConfusion f))
    · rw [card_true] at h
      have z : card Y = 0 := by omega
      have none : ∀ j, Member j Y → False := fun j hj => by
        have := card_pos_of_member hj; omega
      cases a
      · exact .inr (disjoint_lift (fun j _ hy => none j hy) (fun f _ => Bool.noConfusion f))
      · exact .inl ⟨fun _ => rfl,(below_iff_bits Y A).mpr (fun j hj => (none j hj).elim)⟩

/-- The family on the remaining leaves after the first leaf is removed. -/
def reduce (L : List (Mask (n+1))) : List (Mask n) :=
  tails0 L ++ (tails1 L).filter (keep (tails0 L))

theorem reduce_laminar {L : List (Mask (n+1))} (h : Laminar L) : Laminar (reduce L) := by
  have c0 : ∀ B ∈ tails0 L, 2 ≤ card B := by
    intro B m
    have w := h.2.1 _ ((mem_tails0 L B).mp m)
    rwa [card_false] at w
  have chain : ∀ X ∈ tails1 L, ∀ Y ∈ tails1 L, Below X Y ∨ Below Y X := by
    intro X hX Y hY
    exact nested_tail (A := ((true,X) : Mask (n+1))) (B := ((true,Y) : Mask (n+1))) rfl rfl
      (h.2.2 _ ((mem_tails1 L X).mp hX) _ ((mem_tails1 L Y).mp hY))
  have cross : ∀ Y ∈ tails0 L, ∀ X ∈ tails1 L, Disjoint Y X ∨ Below Y X := by
    intro Y hY X hX
    exact cross_tail (A := ((false,Y) : Mask (n+1))) (B := ((true,X) : Mask (n+1))) rfl rfl
      (h.2.2 _ ((mem_tails0 L Y).mp hY) _ ((mem_tails1 L X).mp hX))
  refine ⟨?_,?_,?_⟩
  · apply nodup_join _ _ (nodup_tails0 h.1) (nodup_filter _ _ (nodup_tails1 h.1))
    intro B m w
    exact (keep_true (List.mem_filter.mp w).2).2 m
  · intro B m
    rcases List.mem_append.mp m with m | m
    · exact c0 B m
    · exact (keep_true (List.mem_filter.mp m).2).1
  · intro X hX Y hY
    rcases List.mem_append.mp hX with x0 | x1
    · rcases List.mem_append.mp hY with y0 | y1
      · exact compat_tail (A := ((false,X) : Mask (n+1))) (B := ((false,Y) : Mask (n+1)))
          (h.2.2 _ ((mem_tails0 L X).mp x0) _ ((mem_tails0 L Y).mp y0))
      · rcases cross X x0 Y (List.mem_filter.mp y1).1 with d | e
        · exact .inl d
        · exact .inr (.inl e)
    · rcases List.mem_append.mp hY with y0 | y1
      · rcases cross Y y0 X (List.mem_filter.mp x1).1 with d | e
        · exact .inl (fun i a b => d i b a)
        · exact .inr (.inr e)
      · rcases chain X (List.mem_filter.mp x1).1 Y (List.mem_filter.mp y1).1 with e | e
        · exact .inr (.inl e)
        · exact .inr (.inr e)

theorem mem_reduce_false {L : List (Mask (n+1))} {T : Mask n}
    (m : ((false,T) : Mask (n+1)) ∈ L) : T ∈ reduce L :=
  List.mem_append.mpr (.inl ((mem_tails0 L T).mpr m))

theorem mem_reduce_true {L : List (Mask (n+1))} {T : Mask n}
    (m : ((true,T) : Mask (n+1)) ∈ L) (c : 2 ≤ card T) : T ∈ reduce L := by
  cases hk : keep (tails0 L) T with
  | true =>
    exact List.mem_append.mpr (.inr (List.mem_filter.mpr ⟨(mem_tails1 L T).mpr m,hk⟩))
  | false =>
    rcases keep_false hk with s | w
    · omega
    · exact List.mem_append.mpr (.inl w)

theorem reduce_length (L : List (Mask (n+1))) :
    (reduce L).length = (tails0 L).length + ((tails1 L).filter (keep (tails0 L))).length := by
  unfold reduce
  rw [List.length_append]

/-- A nonempty chain of sets has a least member. -/
theorem chain_min : ∀ l : List (Mask n), l ≠ [] →
    (∀ X ∈ l, ∀ Y ∈ l, Below X Y ∨ Below Y X) → ∃ M ∈ l, ∀ Y ∈ l, Below M Y
  | [], ne, _ => absurd rfl ne
  | [A], _, _ => ⟨A,List.mem_cons.mpr (.inl rfl),fun Y hY => by
      rcases List.mem_cons.mp hY with e | m
      · rw [e]; exact below_refl A
      · cases m⟩
  | A :: B :: l, _, h => by
    obtain ⟨M,hM,least⟩ := chain_min (B :: l) (List.cons_ne_nil _ _)
      (fun X hX Y hY => h X (List.mem_cons.mpr (.inr hX)) Y (List.mem_cons.mpr (.inr hY)))
    rcases h A (List.mem_cons.mpr (.inl rfl)) M (List.mem_cons.mpr (.inr hM)) with b | b
    · refine ⟨A,List.mem_cons.mpr (.inl rfl),fun Y hY => ?_⟩
      rcases List.mem_cons.mp hY with e | m
      · rw [e]; exact below_refl A
      · exact below_trans b (least Y m)
    · refine ⟨M,List.mem_cons.mpr (.inr hM),fun Y hY => ?_⟩
      rcases List.mem_cons.mp hY with e | m
      · rw [e]; exact b
      · exact least Y m

end Masks

/-- A laminar family on `n` leaves with fewer than `n-1` members is not maximal. -/
theorem laminar_extend (em : ∀ P : Prop, P ∨ ¬P) : ∀ {n : ℕ} (L : List (Mask n)),
    Laminar L → L.length + 1 < n →
      ∃ A : Mask n, 2 ≤ card A ∧ A ∉ L ∧ ∀ B ∈ L, Compat A B
  | 0, _, _, h => absurd h (Nat.not_lt_zero _)
  | n+1, L, lam, h => by
    have rl := reduce_laminar lam
    have rlen := reduce_length L
    have len := length_tails L
    have split := filter_split (keep (tails0 L)) (tails1 L)
    by_cases small : (reduce L).length + 1 < n
    · obtain ⟨A',cA,nA,compA⟩ := laminar_extend em (reduce L) rl small
      rcases em (∃ T, T ∈ tails1 L ∧ Below T A') with w | w
      · obtain ⟨T,hT,bT⟩ := w
        have hT' : ((true,T) : Mask (n+1)) ∈ L := (mem_tails1 L T).mp hT
        have cT : 1 ≤ card T := by
          have := lam.2.1 _ hT'
          rw [card_true] at this
          omega
        obtain ⟨t,ht⟩ := exists_member cT
        refine ⟨(true,A'),?_,fun m => nA (mem_reduce_true m cA),?_⟩
        · rw [card_true]; omega
        · rintro ⟨c,Y⟩ hB
          cases c
          · have my := mem_reduce_false hB
            rcases compA Y my with d | b | b
            · exact .inl (disjoint_lift d (fun _ f => Bool.noConfusion f))
            · exfalso
              rcases lam.2.2 _ hT' _ hB with d | b' | b'
              · exact d t.succ ht (member_of_below (below_trans bT b) ht)
              · exact Bool.noConfusion (b'.1 rfl)
              · have e : A' = Y := eq_of_below_card b (card_mono (below_trans b'.2 bT))
                exact nA (by rw [e]; exact my)
            · exact .inr (.inr ⟨fun _ => rfl,b⟩)
          · have nest := nested_tail (A := ((true,T) : Mask (n+1))) (B := ((true,Y) : Mask (n+1)))
              rfl rfl (lam.2.2 _ hT' _ hB)
            by_cases cy : 2 ≤ card Y
            · rcases compA Y (mem_reduce_true hB cy) with d | b | b
              · exfalso
                rcases nest with u | u
                · exact d t (member_of_below bT ht) (member_of_below u ht)
                · obtain ⟨s,hs⟩ := exists_member (A := Y) (by omega)
                  exact d s (member_of_below (below_trans u bT) hs) hs
              · exact .inr (.inl ⟨fun _ => rfl,b⟩)
              · exact .inr (.inr ⟨fun _ => rfl,b⟩)
            · have cB := lam.2.1 _ hB
              rw [card_true] at cB
              rcases nest with u | u
              · have e : T = Y := eq_of_below_card u (by omega)
                exact .inr (.inr ⟨fun _ => rfl,e ▸ bT⟩)
              · exact .inr (.inr ⟨fun _ => rfl,below_trans u bT⟩)
      · refine ⟨(false,A'),?_,fun m => nA (mem_reduce_false m),?_⟩
        · rw [card_false]; exact cA
        · rintro ⟨c,Y⟩ hB
          cases c
          · rcases compA Y (mem_reduce_false hB) with d | b | b
            · exact .inl (disjoint_lift d (fun f _ => Bool.noConfusion f))
            · exact .inr (.inl ⟨fun f => f,b⟩)
            · exact .inr (.inr ⟨fun f => f,b⟩)
          · by_cases cy : 2 ≤ card Y
            · rcases compA Y (mem_reduce_true hB cy) with d | b | b
              · exact .inl (disjoint_lift d (fun f _ => Bool.noConfusion f))
              · exact .inr (.inl ⟨fun _ => rfl,b⟩)
              · exact (w ⟨Y,(mem_tails1 L Y).mpr hB,b⟩).elim
            · rcases single_cases (Y := Y) (A := A') (by omega) with b | d
              · exact (w ⟨Y,(mem_tails1 L Y).mpr hB,b⟩).elim
              · exact .inl (disjoint_lift d (fun f _ => Bool.noConfusion f))
    · have kept : ∀ T ∈ tails1 L, keep (tails0 L) T = true :=
        all_of_filter_length _ _ (by omega)
      rcases em (tails1 L = []) with e | ne
      · refine ⟨full (n+1),?_,?_,fun B _ => .inr (.inr (below_full B))⟩
        · rw [card_full]; omega
        · intro m
          have w : full n ∈ tails1 L := (mem_tails1 L (full n)).mpr m
          rw [e] at w
          cases w
      · have chain : ∀ X ∈ tails1 L, ∀ Y ∈ tails1 L, Below X Y ∨ Below Y X := by
          intro X hX Y hY
          exact nested_tail (A := ((true,X) : Mask (n+1))) (B := ((true,Y) : Mask (n+1))) rfl rfl
            (lam.2.2 _ ((mem_tails1 L X).mp hX) _ ((mem_tails1 L Y).mp hY))
        obtain ⟨M,hM,least⟩ := chain_min (tails1 L) ne chain
        have km := keep_true (kept M hM)
        refine ⟨(false,M),?_,fun m => km.2 ((mem_tails0 L M).mpr m),?_⟩
        · rw [card_false]; exact km.1
        · rintro ⟨c,Y⟩ hB
          cases c
          · rcases cross_tail (A := ((false,Y) : Mask (n+1))) (B := ((true,M) : Mask (n+1)))
              rfl rfl (lam.2.2 _ hB _ ((mem_tails1 L M).mp hM)) with d | b
            · exact .inl (disjoint_lift (fun i a b => d i b a) (fun f _ => Bool.noConfusion f))
            · exact .inr (.inr ⟨fun f => f,b⟩)
          · exact .inr (.inl ⟨fun _ => rfl,least Y ((mem_tails1 L Y).mpr hB)⟩)

theorem laminar_full {n : ℕ} (hn : 2 ≤ n) {K : List (Mask n)} (lam : Laminar K)
    (pr : ∀ A ∈ K, card A < n) : Laminar (full n :: K) := by
  refine ⟨List.nodup_cons.mpr ⟨fun m => ?_,lam.1⟩,?_,?_⟩
  · have w := pr _ m
    rw [card_full] at w
    exact Nat.lt_irrefl n w
  · intro A m
    rcases List.mem_cons.mp m with e | m
    · rw [e,card_full]; exact hn
    · exact lam.2.1 A m
  · intro A hA B hB
    rcases List.mem_cons.mp hA with ea | ma
    · rw [ea]; exact .inr (.inr (below_full B))
    · rcases List.mem_cons.mp hB with eb | mb
      · rw [eb]; exact .inr (.inl (below_full A))
      · exact lam.2.2 A ma B mb

/-- A laminar family of fewer than `n-2` proper clusters admits a further
proper cluster compatible with all of them. -/
theorem proper_extend (em : ∀ P : Prop, P ∨ ¬P) {n : ℕ} (K : List (Mask n))
    (lam : Laminar K) (pr : ∀ A ∈ K, card A < n) (hk : K.length + 2 < n) :
    ∃ A : Mask n, Proper A ∧ A ∉ K ∧ ∀ B ∈ K, Compat A B := by
  obtain ⟨A,cA,nA,comp⟩ := laminar_extend em (full n :: K)
    (laminar_full (by omega) lam pr) (by rw [List.length_cons]; omega)
  refine ⟨A,⟨cA,?_⟩,fun m => nA (List.mem_cons.mpr (.inr m)),
    fun B hB => comp B (List.mem_cons.mpr (.inr hB))⟩
  rcases Nat.lt_or_ge (card A) n with l | g
  · exact l
  · exact absurd (List.mem_cons.mpr (.inl (eq_of_below_card (below_full A)
      (by rw [card_full]; exact g)))) nA

/-- Every laminar family of proper clusters lies in one with exactly `n-2` members. -/
theorem proper_complete (em : ∀ P : Prop, P ∨ ¬P) : ∀ (m : ℕ) {n : ℕ} (K : List (Mask n)),
    Laminar K → (∀ A ∈ K, card A < n) → K.length + 2 + m = n →
      ∃ K' : List (Mask n), Laminar K' ∧ (∀ A ∈ K', card A < n) ∧
        (∀ A ∈ K, A ∈ K') ∧ K'.length + 2 = n
  | 0, _, K, lam, pr, h => ⟨K,lam,pr,fun _ m => m,h⟩
  | m+1, n, K, lam, pr, h => by
    obtain ⟨A,pA,nA,comp⟩ := proper_extend em K lam pr (by omega)
    have lam' : Laminar (A :: K) := by
      refine ⟨List.nodup_cons.mpr ⟨nA,lam.1⟩,?_,?_⟩
      · intro B mB
        rcases List.mem_cons.mp mB with e | mB
        · rw [e]; exact pA.1
        · exact lam.2.1 B mB
      · intro X hX Y hY
        rcases List.mem_cons.mp hX with ex | mx
        · rcases List.mem_cons.mp hY with ey | my
          · rw [ex,ey]; exact .inr (.inl (below_refl A))
          · rw [ex]; exact comp Y my
        · rcases List.mem_cons.mp hY with ey | my
          · rw [ey]; exact compat_symm (comp X mx)
          · exact lam.2.2 X mx Y my
    obtain ⟨K',l',p',sub,len⟩ := proper_complete em m (A :: K) lam' (fun B mB => by
      rcases List.mem_cons.mp mB with e | mB
      · rw [e]; exact pA.2
      · exact pr B mB) (by rw [List.length_cons]; omega)
    exact ⟨K',l',p',fun B mB => sub B (List.mem_cons.mpr (.inr mB)),len⟩

/-- An injective hierarchy with fewer than `n-2` proper clusters is not maximal. -/
theorem hierarchy_not_maximal (em : ∀ P : Prop, P ∨ ¬P) {n k : ℕ} (F : Fin k → Mask n)
    (hF : IsHierarchy F) (inj : Function.Injective F) (hk : k + 2 < n) :
    ∃ A : Mask n, Proper A ∧ (∀ a, F a ≠ A) ∧ ∀ a, Compat A (F a) := by
  have nd : ((List.finRange k).map F).Nodup :=
    nodup_map F _ (PhiMeans.ChoiceFree.TreeClusters.native_nodup_finRange k) (fun a _ b _ e => inj e)
  have lam : Laminar ((List.finRange k).map F) := by
    refine ⟨nd,?_,?_⟩
    · intro A m
      obtain ⟨a,_,e⟩ := List.mem_map.mp m
      rw [← e]; exact (hF.1 a).1
    · intro A hA B hB
      obtain ⟨a,_,e⟩ := List.mem_map.mp hA
      obtain ⟨b,_,f⟩ := List.mem_map.mp hB
      rw [← e,← f]; exact hF.2 a b
  obtain ⟨A,pA,nA,comp⟩ := proper_extend em _ lam (fun A m => by
    obtain ⟨a,_,e⟩ := List.mem_map.mp m
    rw [← e]; exact (hF.1 a).2) (by rw [List.length_map,List.length_finRange]; exact hk)
  exact ⟨A,pA,fun a e => nA (List.mem_map.mpr ⟨a,List.mem_finRange a,e⟩),
    fun a => comp _ (List.mem_map.mpr ⟨a,List.mem_finRange a,rfl⟩)⟩

/-- A maximal hierarchy of proper clusters on `n` leaves has exactly `n-2` members. -/
theorem maximal_hierarchy_count (em : ∀ P : Prop, P ∨ ¬P) {n k : ℕ} (hn : 2 ≤ n)
    (F : Fin k → Mask n) (hF : IsHierarchy F) (inj : Function.Injective F)
    (hmax : ∀ A : Mask n, Proper A → (∀ a, Compat A (F a)) → ∃ a, F a = A) : k + 2 = n := by
  have le := hierarchy_length hn F hF inj
  rcases Nat.lt_or_ge (k+2) n with l | g
  · obtain ⟨A,pA,ne,comp⟩ := hierarchy_not_maximal em F hF inj l
    obtain ⟨a,e⟩ := hmax A pA comp
    exact absurd e (ne a)
  · omega

/-- The coefficient vector equal to `e` on the listed clusters and zero elsewhere. -/
def listVector {n : ℕ} (K : List (Mask n)) (e : C) : Fin (ProperClusterIndex.size n) → C :=
  fun i => if cluster i ∈ K then e else 0

theorem list_le {n : ℕ} (K : List (Mask n)) {e : C} (he : 0 ≤ e)
    (i : Fin (ProperClusterIndex.size n)) : 0 ≤ listVector K e i ∧ listVector K e i ≤ e := by
  change 0 ≤ (if cluster i ∈ K then e else 0) ∧ (if cluster i ∈ K then e else 0) ≤ e
  by_cases h : cluster i ∈ K
  · rw [if_pos h]; exact ⟨he,le_rfl⟩
  · rw [if_neg h]; exact ⟨le_rfl,he⟩

theorem list_support {n : ℕ} (K : List (Mask n)) {e : C} {i : Fin (ProperClusterIndex.size n)}
    (h : listVector K e i ≠ 0) : cluster i ∈ K :=
  Decidable.byContradiction (fun w => h (by
    change (if cluster i ∈ K then e else 0) = 0
    exact if_neg w))

theorem list_value {n : ℕ} (K : List (Mask n)) (e : C) {i : Fin (ProperClusterIndex.size n)}
    (h : cluster i ∈ K) : listVector K e i = e := by
  change (if cluster i ∈ K then e else 0) = e
  exact if_pos h

/-- Every cell of the unit slice is a face of a cell with exactly `n-2` clusters:
the nonzero coordinates of any point are nonzero coordinates of a point whose
support has `n-2` members. -/
theorem cell_in_full_cell (em : ∀ P : Prop, P ∨ ¬P) {n : ℕ} (hn : 3 ≤ n)
    (x : ProjectiveTree n) :
    ∃ y : ProjectiveTree n, (∀ i, coordinates x.val i ≠ 0 → coordinates y.val i ≠ 0) ∧
      ∃ p : Fin (n-2) → Fin (ProperClusterIndex.size n), Function.Injective p ∧
        ∀ j, coordinates y.val (p j) ≠ 0 := by
  have h2 : 2 ≤ n := by omega
  have adm := coordinates_admissible em h2 x.val x.property.1
  obtain ⟨l,nd,sp⟩ := list_of_pred em _ (fun i => coordinates x.val i ≠ 0)
  have lamK : Laminar (l.map cluster) := by
    refine ⟨nodup_map cluster l nd (fun a _ b _ e => cluster_injective e),?_,?_⟩
    · intro A m
      obtain ⟨a,_,e⟩ := List.mem_map.mp m
      rw [← e]; exact (cluster_proper a).1
    · intro A hA B hB
      obtain ⟨a,ha,e⟩ := List.mem_map.mp hA
      obtain ⟨b,hb,f⟩ := List.mem_map.mp hB
      rw [← e,← f]; exact adm.2 a b ((sp a).mp ha) ((sp b).mp hb)
  have prK : ∀ A ∈ l.map cluster, card A < n := by
    intro A m
    obtain ⟨a,_,e⟩ := List.mem_map.mp m
    rw [← e]; exact (cluster_proper a).2
  have count := laminar_length _ (laminar_full h2 lamK prK) (List.cons_ne_nil _ _)
  rw [List.length_cons] at count
  obtain ⟨K',lam',pr',sub,len⟩ := proper_complete em (n - 2 - (l.map cluster).length)
    (l.map cluster) lamK prK (by omega)
  have hs : 0 < ProperClusterIndex.size n :=
    (clusterIndex (pre n 2) (proper_pre (Nat.le_refl 2) hn)).pos
  have he : 0 < natInverse (ProperClusterIndex.size n) := natInverse_positive hs
  have small : finSum (listVector K' (natInverse (ProperClusterIndex.size n))) ≤ 1 := by
    have a := sum_mono (listVector K' (natInverse (ProperClusterIndex.size n)))
      (fun _ => natInverse (ProperClusterIndex.size n)) (fun i => (list_le K' he.le i).2)
    rw [sum_constant,natInverse_cancel hs] at a
    exact a
  have adm' : Admissible (listVector K' (natInverse (ProperClusterIndex.size n))) :=
    ⟨fun i => (list_le K' he.le i).1,
      fun i j hi hj => lam'.2.2 _ (list_support K' hi) _ (list_support K' hj)⟩
  obtain ⟨p0,inj0,mem0,_⟩ := list_to_fin K' lam'.1
  have el : n - 2 = K'.length := by omega
  refine ⟨smallCoefficientTree em h2 _ adm' small,?_,
    fun j => clusterIndex (p0 (Fin.cast el j)) ⟨lam'.2.1 _ (mem0 _),pr' _ (mem0 _)⟩,?_,?_⟩
  · intro i hi
    rw [coordinates_smallCoefficientTree,
      list_value K' _ (sub _ (List.mem_map.mpr ⟨i,(sp i).mpr hi,rfl⟩))]
    exact he.ne'
  · intro i j h
    have e := congrArg cluster h
    rw [cluster_clusterIndex,cluster_clusterIndex] at e
    have c := congrArg Fin.val (inj0 e)
    exact Fin.ext c
  · intro j
    rw [coordinates_smallCoefficientTree,list_value K' _ (by rw [cluster_clusterIndex]; exact mem0 _)]
    exact he.ne'

/-- A maximal hierarchy on `n` leaves, in the sense of the collision criterion, has
exactly `n-2` clusters. These are the hierarchies of rooted binary trees. -/
theorem maximal_hierarchy_size (em : ∀ P : Prop, P ∨ ¬P) {n : ℕ} (hn : 2 ≤ n)
    (H : Fin (ProperClusterIndex.size n) → Prop) (hH : MaximalHierarchy H) :
    ∃ p : Fin (n-2) → Fin (ProperClusterIndex.size n), Function.Injective p ∧
      ∀ i, H i ↔ ∃ j, p j = i := by
  obtain ⟨l,nd,sp⟩ := list_of_pred em _ H
  have lamK : Laminar (l.map cluster) := by
    refine ⟨nodup_map cluster l nd (fun a _ b _ e => cluster_injective e),?_,?_⟩
    · intro A m
      obtain ⟨a,_,e⟩ := List.mem_map.mp m
      rw [← e]; exact (cluster_proper a).1
    · intro A hA B hB
      obtain ⟨a,ha,e⟩ := List.mem_map.mp hA
      obtain ⟨b,hb,f⟩ := List.mem_map.mp hB
      rw [← e,← f]; exact hH.1 a b ((sp a).mp ha) ((sp b).mp hb)
  have prK : ∀ A ∈ l.map cluster, card A < n := by
    intro A m
    obtain ⟨a,_,e⟩ := List.mem_map.mp m
    rw [← e]; exact (cluster_proper a).2
  have count := laminar_length _ (laminar_full hn lamK prK) (List.cons_ne_nil _ _)
  rw [List.length_cons,List.length_map] at count
  have enough : n ≤ l.length + 2 := by
    rcases Nat.lt_or_ge (l.length + 2) n with lt | ge
    · exfalso
      obtain ⟨A,pA,nA,comp⟩ := proper_extend em (l.map cluster) lamK prK
        (by rw [List.length_map]; exact lt)
      have hi : H (clusterIndex A pA) := hH.2 _ (fun j hj => by
        rw [cluster_clusterIndex]
        exact comp _ (List.mem_map.mpr ⟨j,(sp j).mpr hj,rfl⟩))
      exact nA (List.mem_map.mpr ⟨clusterIndex A pA,(sp _).mpr hi,by rw [cluster_clusterIndex]⟩)
    · exact ge
  obtain ⟨p0,inj0,mem0,sur0⟩ := list_to_fin l nd
  have el : n - 2 = l.length := by omega
  refine ⟨fun j => p0 (Fin.cast el j),fun i j h => ?_,fun i => ⟨fun hi => ?_,?_⟩⟩
  · have c := congrArg Fin.val (inj0 h)
    exact Fin.ext c
  · obtain ⟨j,hj⟩ := sur0 i ((sp i).mpr hi)
    refine ⟨Fin.cast el.symm j,?_⟩
    have back : Fin.cast el (Fin.cast el.symm j) = j := Fin.ext rfl
    change p0 (Fin.cast el (Fin.cast el.symm j)) = i
    rw [back]
    exact hj
  · rintro ⟨j,rfl⟩
    exact (sp _).mp (mem0 _)

end PHI1Paper.TreeMaximal
