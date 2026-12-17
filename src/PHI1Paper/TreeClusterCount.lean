module

public import PHI1ACFree.ClusterHeights
public import PHI1ACFree.MaskCounting
public import PHI1ACFree.Native.ChoiceFreeTreeClusterRelabeling

@[expose] public section

/-! # The number of clusters in a hierarchy

A family of pairwise nested or disjoint subsets of `n` leaves, each with at
least two members, has at most `n-1` members. Consequently a hierarchy of
proper clusters has at most `n-2` members. This is the counting step behind
the statement that the projectivized ultrametric space on `n` leaves is a
polyhedral set of dimension `n-2`.

The proof removes the first leaf. Tails of the masks that omit this leaf
remain distinct and keep at least two members. Tails of the masks that
contain it form a chain. At most one of them is lost, either because it
becomes a singleton or because it coincides with a tail of the first kind.
Lists carry the count, and no enumeration is selected.
-/

namespace PHI1Paper.TreeClusterCount

open PHI1ACFree MaskAlgebra ClusterHeights

set_option autoImplicit false

private instance maskEquality {n : ℕ} : DecidableEq (Mask n) := maskDecidableEq n

section Lists

variable {α β : Type}

theorem filter_length_all (p : α → Bool) :
    ∀ l : List α, (∀ a ∈ l, p a = true) → (l.filter p).length = l.length
  | [], _ => rfl
  | a :: l, h => by
    have ha : p a = true := h a (List.mem_cons.mpr (.inl rfl))
    rw [List.filter_cons_of_pos ha,List.length_cons,List.length_cons,
      filter_length_all p l (fun b hb => h b (List.mem_cons.mpr (.inr hb)))]

/-- If at most one member of a list without repetition fails a test, filtering
loses at most one entry. -/
theorem filter_length_one (p : α → Bool) :
    ∀ l : List α, l.Nodup → (∀ a ∈ l, ∀ b ∈ l, p a = false → p b = false → a = b) →
      l.length ≤ (l.filter p).length + 1
  | [], _, _ => Nat.zero_le _
  | a :: l, hn, h => by
    have hn' := List.nodup_cons.mp hn
    have hl : ∀ x ∈ l, ∀ y ∈ l, p x = false → p y = false → x = y :=
      fun x hx y hy => h x (List.mem_cons.mpr (.inr hx)) y (List.mem_cons.mpr (.inr hy))
    cases ha : p a with
    | true =>
      rw [List.filter_cons_of_pos ha,List.length_cons,List.length_cons]
      exact Nat.succ_le_succ (filter_length_one p l hn'.2 hl)
    | false =>
      rw [List.filter_cons_of_neg (fun w => Bool.noConfusion (ha.symm.trans w)),List.length_cons]
      have all : ∀ b ∈ l, p b = true := by
        intro b hb
        cases hb' : p b with
        | true => rfl
        | false =>
          have e := h a (List.mem_cons.mpr (.inl rfl)) b (List.mem_cons.mpr (.inr hb)) ha hb'
          exact absurd (e ▸ hb) hn'.1
      rw [filter_length_all p l all]

theorem filter_split (p : α → Bool) :
    ∀ l : List α, (l.filter p).length + (l.filter (fun a => !p a)).length = l.length
  | [] => rfl
  | a :: l => by
    have ih := filter_split p l
    cases ha : p a with
    | true =>
      rw [List.filter_cons_of_pos ha,
        List.filter_cons_of_neg (fun w => by simp [ha] at w),
        List.length_cons,List.length_cons]
      omega
    | false =>
      rw [List.filter_cons_of_neg (fun w => Bool.noConfusion (ha.symm.trans w)),
        List.filter_cons_of_pos (by simp [ha]),List.length_cons,List.length_cons]
      omega

theorem nodup_filter (p : α → Bool) : ∀ l : List α, l.Nodup → (l.filter p).Nodup
  | [], _ => List.nodup_nil
  | a :: l, h => by
    have h' := List.nodup_cons.mp h
    cases ha : p a with
    | true =>
      rw [List.filter_cons_of_pos ha]
      exact List.nodup_cons.mpr ⟨fun m => h'.1 (List.mem_filter.mp m).1,nodup_filter p l h'.2⟩
    | false =>
      rw [List.filter_cons_of_neg (fun w => Bool.noConfusion (ha.symm.trans w))]
      exact nodup_filter p l h'.2

theorem nodup_map (f : α → β) : ∀ l : List α, l.Nodup →
    (∀ a ∈ l, ∀ b ∈ l, f a = f b → a = b) → (l.map f).Nodup
  | [], _, _ => List.nodup_nil
  | a :: l, h, inj => by
    have h' := List.nodup_cons.mp h
    rw [List.map_cons]
    refine List.nodup_cons.mpr ⟨?_,nodup_map f l h'.2 (fun x hx y hy =>
      inj x (List.mem_cons.mpr (.inr hx)) y (List.mem_cons.mpr (.inr hy)))⟩
    intro m
    obtain ⟨b,hb,e⟩ := List.mem_map.mp m
    have w := inj b (List.mem_cons.mpr (.inr hb)) a (List.mem_cons.mpr (.inl rfl)) e
    exact h'.1 (w ▸ hb)

theorem nodup_join : ∀ l₁ l₂ : List α, l₁.Nodup → l₂.Nodup →
    (∀ a ∈ l₁, a ∉ l₂) → (l₁ ++ l₂).Nodup
  | [], _, _, h₂, _ => h₂
  | a :: l₁, l₂, h₁, h₂, d => by
    have h' := List.nodup_cons.mp h₁
    rw [List.cons_append]
    refine List.nodup_cons.mpr ⟨?_,nodup_join l₁ l₂ h'.2 h₂
      (fun x hx => d x (List.mem_cons.mpr (.inr hx)))⟩
    intro m
    rcases List.mem_append.mp m with m | m
    · exact h'.1 m
    · exact d a (List.mem_cons.mpr (.inl rfl)) m

end Lists

section Masks

variable {n : ℕ}

theorem card_false (B : Mask n) : card (n := n+1) (false,B) = card B := by
  simp only [card,Bool.false_eq_true,↓reduceIte,zero_add]

theorem card_true (B : Mask n) : card (n := n+1) (true,B) = 1 + card B := by
  simp only [card,↓reduceIte]

theorem compat_tail {A B : Mask (n+1)} (h : Compat A B) : Compat A.2 B.2 := by
  rcases h with h | h | h
  · exact .inl (fun j x y => h j.succ x y)
  · exact .inr (.inl h.2)
  · exact .inr (.inr h.2)

/-- Two compatible masks containing the first leaf have nested tails. -/
theorem nested_tail {A B : Mask (n+1)} (ha : A.1 = true) (hb : B.1 = true)
    (h : Compat A B) : Below A.2 B.2 ∨ Below B.2 A.2 := by
  rcases h with h | h | h
  · exact (h 0 ha hb).elim
  · exact .inl h.2
  · exact .inr h.2

/-- A mask omitting the first leaf and a compatible mask containing it. -/
theorem cross_tail {A B : Mask (n+1)} (ha : A.1 = false) (hb : B.1 = true)
    (h : Compat A B) : Disjoint A.2 B.2 ∨ Below A.2 B.2 := by
  rcases h with h | h | h
  · exact .inl (fun j x y => h j.succ x y)
  · exact .inr h.2
  · exact Bool.noConfusion (ha.symm.trans (h.1 hb))

theorem eq_of_below_card {n : ℕ} {A B : Mask n} (h : Below A B) (c : card B ≤ card A) :
    A = B := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rcases A with ⟨a,A⟩
    rcases B with ⟨b,B⟩
    have m : card A ≤ card B := card_mono h.2
    have hh : a = true → b = true := h.1
    have t : Below A B := h.2
    cases a <;> cases b <;> simp only [card,Bool.false_eq_true,↓reduceIte] at c
    · rw [ih t (by omega)]
    · exfalso; omega
    · exact Bool.noConfusion (hh rfl)
    · rw [ih t (by omega)]

theorem exists_member {n : ℕ} {A : Mask n} (h : 1 ≤ card A) : ∃ i, Member i A := by
  induction n with
  | zero => exact absurd h (Nat.not_succ_le_zero 0)
  | succ n ih =>
    rcases A with ⟨a,A⟩
    cases a
    · rw [card_false] at h
      obtain ⟨j,hj⟩ := ih h
      exact ⟨j.succ,hj⟩
    · exact ⟨0,rfl⟩

/-- Tails of the listed masks that omit the first leaf. -/
def tails0 (L : List (Mask (n+1))) : List (Mask n) :=
  (L.filter (fun A => !A.1)).map (fun A => A.2)

/-- Tails of the listed masks that contain the first leaf. -/
def tails1 (L : List (Mask (n+1))) : List (Mask n) :=
  (L.filter (fun A => A.1)).map (fun A => A.2)

theorem mem_tails0 (L : List (Mask (n+1))) (B : Mask n) :
    B ∈ tails0 L ↔ ((false,B) : Mask (n+1)) ∈ L := by
  constructor
  · intro m
    obtain ⟨A,hA,e⟩ := List.mem_map.mp m
    obtain ⟨hL,hp⟩ := List.mem_filter.mp hA
    rcases A with ⟨a,A⟩
    have e' : A = B := e
    cases a
    · subst e'; exact hL
    · exact Bool.noConfusion hp
  · intro m
    exact List.mem_map.mpr ⟨(false,B),List.mem_filter.mpr ⟨m,rfl⟩,rfl⟩

theorem mem_tails1 (L : List (Mask (n+1))) (B : Mask n) :
    B ∈ tails1 L ↔ ((true,B) : Mask (n+1)) ∈ L := by
  constructor
  · intro m
    obtain ⟨A,hA,e⟩ := List.mem_map.mp m
    obtain ⟨hL,hp⟩ := List.mem_filter.mp hA
    rcases A with ⟨a,A⟩
    have e' : A = B := e
    cases a
    · exact Bool.noConfusion hp
    · subst e'; exact hL
  · intro m
    exact List.mem_map.mpr ⟨(true,B),List.mem_filter.mpr ⟨m,rfl⟩,rfl⟩

theorem length_tails (L : List (Mask (n+1))) :
    (tails1 L).length + (tails0 L).length = L.length := by
  unfold tails0 tails1
  rw [List.length_map,List.length_map]
  exact filter_split (fun A : Mask (n+1) => A.1) L

theorem nodup_tails0 {L : List (Mask (n+1))} (h : L.Nodup) : (tails0 L).Nodup := by
  unfold tails0
  apply nodup_map _ _ (nodup_filter _ L h)
  intro A hA B hB e
  have pa := (List.mem_filter.mp hA).2
  have pb := (List.mem_filter.mp hB).2
  rcases A with ⟨a,A⟩
  rcases B with ⟨b,B⟩
  have e' : A = B := e
  cases a
  · cases b
    · subst e'; rfl
    · exact Bool.noConfusion pb
  · exact Bool.noConfusion pa

theorem nodup_tails1 {L : List (Mask (n+1))} (h : L.Nodup) : (tails1 L).Nodup := by
  unfold tails1
  apply nodup_map _ _ (nodup_filter _ L h)
  intro A hA B hB e
  have pa := (List.mem_filter.mp hA).2
  have pb := (List.mem_filter.mp hB).2
  rcases A with ⟨a,A⟩
  rcases B with ⟨b,B⟩
  have e' : A = B := e
  cases a
  · exact Bool.noConfusion pa
  · cases b
    · exact Bool.noConfusion pb
    · subst e'; rfl

/-- The tails that are kept from the second kind. -/
def keep (T : List (Mask n)) (B : Mask n) : Bool :=
  decide (2 ≤ card B) && !decide (B ∈ T)

theorem keep_true {T : List (Mask n)} {B : Mask n} (h : keep T B = true) :
    2 ≤ card B ∧ B ∉ T := by
  unfold keep at h
  rw [Bool.and_eq_true] at h
  refine ⟨of_decide_eq_true h.1,fun m => ?_⟩
  have z := h.2
  rw [decide_eq_true m] at z
  exact Bool.noConfusion z

theorem keep_false {T : List (Mask n)} {B : Mask n} (h : keep T B = false) :
    card B < 2 ∨ B ∈ T := by
  by_cases c : 2 ≤ card B
  · by_cases m : B ∈ T
    · exact .inr m
    · unfold keep at h
      rw [decide_eq_true c,decide_eq_false m] at h
      exact Bool.noConfusion h
  · exact .inl (Nat.lt_of_not_le c)

end Masks

/-- Pairwise compatible distinct masks with at least two members each. -/
def Laminar {n : ℕ} (L : List (Mask n)) : Prop :=
  L.Nodup ∧ (∀ A ∈ L, 2 ≤ card A) ∧ ∀ A ∈ L, ∀ B ∈ L, Compat A B

/-- A nonempty laminar list on `n` leaves has at most `n-1` members. -/
theorem laminar_length : ∀ {n : ℕ} (L : List (Mask n)), Laminar L → L ≠ [] → L.length + 1 ≤ n
  | 0, L, h, ne => by
    cases L with
    | nil => exact absurd rfl ne
    | cons A L =>
      exact absurd (h.2.1 A (List.mem_cons.mpr (.inl rfl))) (Nat.not_succ_le_zero 1)
  | n+1, L, h, ne => by
    obtain ⟨A₀,hA₀⟩ : ∃ A, A ∈ L := by
      cases L with
      | nil => exact absurd rfl ne
      | cons A _ => exact ⟨A,List.mem_cons.mpr (.inl rfl)⟩
    have big : 1 ≤ n := by
      have a := h.2.1 A₀ hA₀
      have b := card_le A₀
      omega
    have c0 : ∀ B ∈ tails0 L, 2 ≤ card B := by
      intro B m
      have w := h.2.1 _ ((mem_tails0 L B).mp m)
      rwa [card_false] at w
    have c1 : ∀ B ∈ tails1 L, 1 ≤ card B := by
      intro B m
      have w := h.2.1 _ ((mem_tails1 L B).mp m)
      rw [card_true] at w
      omega
    have chain : ∀ X ∈ tails1 L, ∀ Y ∈ tails1 L, Below X Y ∨ Below Y X := by
      intro X hX Y hY
      exact nested_tail (A := ((true,X) : Mask (n+1))) (B := ((true,Y) : Mask (n+1))) rfl rfl
        (h.2.2 _ ((mem_tails1 L X).mp hX) _ ((mem_tails1 L Y).mp hY))
    have cross : ∀ Y ∈ tails0 L, ∀ X ∈ tails1 L, Disjoint Y X ∨ Below Y X := by
      intro Y hY X hX
      exact cross_tail (A := ((false,Y) : Mask (n+1))) (B := ((true,X) : Mask (n+1))) rfl rfl
        (h.2.2 _ ((mem_tails0 L Y).mp hY) _ ((mem_tails1 L X).mp hX))
    have one : ∀ X ∈ tails1 L, ∀ Y ∈ tails1 L, Below X Y →
        (card X < 2 ∨ X ∈ tails0 L) → (card Y < 2 ∨ Y ∈ tails0 L) → X = Y := by
      intro X hX Y hY b bx by'
      rcases by' with sy | my
      · rcases bx with sx | mx
        · have u := c1 X hX
          exact eq_of_below_card b (by omega)
        · have u := card_mono b
          have v := c0 X mx
          exfalso; omega
      · rcases cross Y my X hX with d | e
        · obtain ⟨i,hi⟩ := exists_member (c1 X hX)
          exact (d i (member_of_below b hi) hi).elim
        · exact eq_of_below_card b (card_mono e)
    have lost : (tails1 L).length ≤ ((tails1 L).filter (keep (tails0 L))).length + 1 := by
      apply filter_length_one _ _ (nodup_tails1 h.1)
      intro X hX Y hY fx fy
      rcases chain X hX Y hY with b | b
      · exact one X hX Y hY b (keep_false fx) (keep_false fy)
      · exact (one Y hY X hX b (keep_false fy) (keep_false fx)).symm
    have lam : Laminar (tails0 L ++ (tails1 L).filter (keep (tails0 L))) := by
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
    have len := length_tails L
    have app : (tails0 L ++ (tails1 L).filter (keep (tails0 L))).length =
        (tails0 L).length + ((tails1 L).filter (keep (tails0 L))).length := by
      rw [List.length_append]
    rcases Nat.eq_zero_or_pos (tails0 L ++ (tails1 L).filter (keep (tails0 L))).length with z | p
    · omega
    · have ih := laminar_length _ lam (fun e => by rw [e] at p; exact Nat.lt_irrefl 0 p)
      omega

/-- An injective hierarchy of proper clusters on `n` leaves has at most `n-2` members. -/
theorem hierarchy_length {n k : ℕ} (hn : 2 ≤ n) (F : Fin k → Mask n) (hF : IsHierarchy F)
    (inj : Function.Injective F) : k + 2 ≤ n := by
  have nd : ((List.finRange k).map F).Nodup :=
    nodup_map F _ (PhiMeans.ChoiceFree.TreeClusters.native_nodup_finRange k) (fun a _ b _ e => inj e)
  have lam : Laminar (full n :: (List.finRange k).map F) := by
    refine ⟨List.nodup_cons.mpr ⟨?_,nd⟩,?_,?_⟩
    · intro m
      obtain ⟨a,_,e⟩ := List.mem_map.mp m
      have p := (hF.1 a).2
      rw [e,card_full] at p
      exact Nat.lt_irrefl n p
    · intro A m
      rcases List.mem_cons.mp m with e | m
      · rw [e,card_full]; exact hn
      · obtain ⟨a,_,e⟩ := List.mem_map.mp m
        rw [← e]; exact (hF.1 a).1
    · intro A hA B hB
      rcases List.mem_cons.mp hA with ea | ma
      · rw [ea]; exact .inr (.inr (below_full B))
      · rcases List.mem_cons.mp hB with eb | mb
        · rw [eb]; exact .inr (.inl (below_full A))
        · obtain ⟨a,_,e⟩ := List.mem_map.mp ma
          obtain ⟨b,_,f⟩ := List.mem_map.mp mb
          rw [← e,← f]; exact hF.2 a b
  have w := laminar_length _ lam (List.cons_ne_nil _ _)
  rw [List.length_cons,List.length_map,List.length_finRange] at w
  omega

end PHI1Paper.TreeClusterCount
