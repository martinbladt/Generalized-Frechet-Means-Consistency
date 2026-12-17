module

public import Mathlib.Data.Fintype.Powerset
public import Mathlib.Data.Fin.Tuple.Basic
public import Lean.Elab.Tactic.Omega

@[expose] public section

/-! # Finite combinatorial core of PHI1 Appendix E

The carrier remains Finset (Fin n), but membership is read directly from the
underlying multiset and the finite universe is the explicit list finRange.
This avoids the generic SetLike/Fintype proofs that import classical choice.
Compatibility is the usual elementwise disjointness-or-inclusion relation.
All inverse witnesses are obtained by finite existential elimination in Prop.
-/
namespace PhiMeans.ChoiceFree.TreeClusters
variable {n : ℕ}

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

private theorem native_list_exists_cons_perm {α : Type*} (a : α) :
    ∀ {s : List α}, a ∈ s → ∃ t : List α, s.Perm (a :: t) := by
  intro s
  induction s with
  | nil => intro ha; cases ha
  | cons b s ih =>
    intro ha
    rcases List.mem_cons.mp ha with he | he
    · subst b
      exact ⟨s, List.Perm.refl _⟩
    · obtain ⟨t, ht⟩ := ih he
      exact ⟨b :: t, (List.Perm.cons b ht).trans (List.Perm.swap a b t)⟩

private theorem native_list_card_le {α : Type*} [DecidableEq α] :
    ∀ {s t : List α}, s.Nodup → (∀ a, a ∈ s → a ∈ t) →
      s.length ≤ t.length := by
  intro s
  induction s with
  | nil => intro t _ _; exact Nat.zero_le t.length
  | cons a s ih =>
    intro t hs h
    have hs' := List.nodup_cons.mp hs
    obtain ⟨r, hr⟩ := native_list_exists_cons_perm a (h a List.mem_cons_self)
    have hsr : ∀ x, x ∈ s → x ∈ r := by
      intro x hx
      have hm := hr.mem_iff.mp (h x (List.mem_cons_of_mem a hx))
      rcases List.mem_cons.mp hm with he | he
      · exact (hs'.1 (he ▸ hx)).elim
      · exact he
    calc
      (a :: s).length ≤ (a :: r).length := by
        simpa only [List.length_cons] using Nat.succ_le_succ (ih hs'.2 hsr)
      _ = t.length := hr.length_eq.symm

private theorem native_list_erase_card {α : Type*} [DecidableEq α]
    {s : List α} (hs : s.Nodup) {a : α} (ha : a ∈ s) :
    (s.filter (fun x => decide (x ≠ a))).length + 1 = s.length := by
  simpa only [List.length_cons] using (native_list_perm_filter_ne a hs ha).length_eq.symm

/-- Membership read from the underlying multiset, without a SetLike instance. -/
def Member (i : Fin n) (A : Finset (Fin n)) : Prop := i ∈ A.val

private instance member_decidable (i : Fin n) (A : Finset (Fin n)) :
    Decidable (Member i A) := inferInstanceAs (Decidable (i ∈ A.val))

/-- Elementwise inclusion for finite leaf sets. -/
def Included (A B : Finset (Fin n)) : Prop := ∀ i, Member i A → Member i B

def IsCl (A : Finset (Fin n)) : Prop := 2 ≤ A.card ∧ A.card < n

/-- Two clusters are compatible exactly when disjoint or nested. -/
def Compat (A B : Finset (Fin n)) : Prop :=
  (∀ i, Member i A → Member i B → False) ∨ Included A B ∨ Included B A

theorem native_nodup_finRange (n : ℕ) : (List.finRange n).Nodup := by
  induction n with
  | zero => rw [List.finRange_zero]; exact List.nodup_nil
  | succ n ih =>
    rw [List.finRange_succ]
    refine List.nodup_cons.mpr ⟨?_, ih.map (Fin.succ_injective n)⟩
    intro h
    obtain ⟨j, _, hj⟩ := List.mem_map.mp h
    exact Fin.succ_ne_zero j hj

/-- The canonical finite universe, with no Fintype construction. -/
def finUniverse (n : ℕ) : Finset (Fin n) :=
  ⟨(List.finRange n : Multiset (Fin n)), native_nodup_finRange n⟩

/-- Deletion is the explicit decidable filter on the underlying multiset. -/
def eraseCluster (A : Finset (Fin n)) (i : Fin n) : Finset (Fin n) :=
  ⟨A.val.filter (fun j => j ≠ i), Multiset.Nodup.filter _ A.nodup⟩

/-- The co-singleton cluster omitting the displayed leaf. -/
def coSingleton (i : Fin n) : Finset (Fin n) := eraseCluster (finUniverse n) i

private theorem member_universe (i : Fin n) : Member i (finUniverse n) :=
  List.mem_finRange i

private theorem card_universe : (finUniverse n).card = n := List.length_finRange

private theorem member_erase {A : Finset (Fin n)} {i j : Fin n} :
    Member j (eraseCluster A i) ↔ Member j A ∧ j ≠ i :=
  Multiset.mem_filter

private theorem member_coSingleton (i j : Fin n) : Member j (coSingleton i) ↔ j ≠ i :=
  ⟨fun h => (member_erase.mp h).2,
    fun h => member_erase.mpr ⟨member_universe j, h⟩⟩

private theorem raw_multiset_ext {α : Type*} [DecidableEq α] (s t : Multiset α) :
    s.Nodup → t.Nodup → (∀ a, a ∈ s ↔ a ∈ t) → s = t := by
  refine Quotient.inductionOn₂ s t ?_
  intro l m hl hm h
  exact Quotient.sound (native_list_ext hl hm h)

private theorem native_set_ext {A B : Finset (Fin n)}
    (h : ∀ i, Member i A ↔ Member i B) : A = B :=
  Finset.eq_of_veq (raw_multiset_ext A.val B.val A.nodup B.nodup h)

private theorem raw_multiset_card_le {α : Type*} [DecidableEq α] (s t : Multiset α) :
    s.Nodup → (∀ a, a ∈ s → a ∈ t) → s.card ≤ t.card := by
  refine Quotient.inductionOn₂ s t ?_
  intro l m hl h
  exact native_list_card_le hl h

private theorem native_card_le {A B : Finset (Fin n)} (h : Included A B) :
    A.card ≤ B.card :=
  raw_multiset_card_le A.val B.val A.nodup h

private theorem raw_multiset_erase_card {α : Type*} [DecidableEq α]
    (s : Multiset α) (a : α) :
    s.Nodup → a ∈ s → (s.filter (fun x => x ≠ a)).card + 1 = s.card := by
  refine Quotient.inductionOn s ?_
  intro l hl ha
  exact native_list_erase_card hl ha

private theorem native_erase_card {A : Finset (Fin n)} {i : Fin n}
    (hi : Member i A) : (eraseCluster A i).card + 1 = A.card :=
  raw_multiset_erase_card A.val i A.nodup hi

private theorem native_eq_of_subset_card_le {A B : Finset (Fin n)}
    (hAB : Included A B) (hcard : B.card ≤ A.card) : A = B := by
  apply native_set_ext
  intro i
  constructor
  · exact hAB i
  · intro hiB
    by_cases hiA : Member i A
    · exact hiA
    · have hsub : Included A (eraseCluster B i) := by
        intro j hj
        refine member_erase.mpr ⟨hAB j hj, ?_⟩
        intro e
        exact hiA (e ▸ hj)
      have hle := native_card_le hsub
      have he := native_erase_card hiB
      omega

private def singletonCluster (i : Fin n) : Finset (Fin n) :=
  ⟨({i} : Multiset (Fin n)), Multiset.nodup_singleton i⟩

private theorem member_singleton (i j : Fin n) : Member j (singletonCluster i) ↔ j = i :=
  Multiset.mem_singleton

private theorem card_singleton (i : Fin n) : (singletonCluster i).card = 1 := rfl

private theorem all_or_counterexample {α : Type*} (p : α → Prop) [DecidablePred p]
    (l : List α) :
    (∀ a, a ∈ l → p a) ∨ ∃ a, a ∈ l ∧ ¬ p a := by
  induction l with
  | nil => exact Or.inl (fun _ h => nomatch h)
  | cons a l ih =>
    by_cases ha : p a
    · rcases ih with h | ⟨b, hb, hp⟩
      · left
        intro b hb
        rcases List.mem_cons.mp hb with e | hb
        · exact e.symm ▸ ha
        · exact h b hb
      · exact Or.inr ⟨b, List.Mem.tail _ hb, hp⟩
    · exact Or.inr ⟨a, List.Mem.head _, ha⟩

private theorem finiteWitnesses {Y : Type*} (k : ℕ) {P : Fin k → Y → Prop}
    (h : ∀ i, ∃ y, P i y) : ∃ f : Fin k → Y, ∀ i, P i (f i) := by
  induction k with
  | zero => exact ⟨Fin.elim0, fun j => Fin.elim0 j⟩
  | succ k ih =>
    obtain ⟨y, hy⟩ := h 0
    obtain ⟨g, hg⟩ := ih (fun i => h i.succ)
    refine ⟨Fin.cons y g, fun i => ?_⟩
    refine Fin.cases ?_ (fun j => ?_) i
    · simpa only [Fin.cons_zero] using hy
    · simpa only [Fin.cons_succ] using hg j

lemma card_erase_univ (i : Fin n) : (coSingleton i).card = n - 1 := by
  have h := native_erase_card (member_universe i)
  rw [card_universe] at h
  change (eraseCluster (finUniverse n) i).card = n - 1
  omega

lemma eq_erase_of_card {B : Finset (Fin n)} (hB : B.card = n - 1) (hn : 1 ≤ n) :
    ∃ j, B = coSingleton j := by
  rcases all_or_counterexample (fun i => Member i B) (List.finRange n) with hall | hmiss
  · have hsub : Included (finUniverse n) B := fun i _ => hall i (List.mem_finRange i)
    have hcard := native_card_le hsub
    rw [card_universe, hB] at hcard
    exact (Nat.not_le_of_lt
      (Nat.sub_lt_of_pos_le (Nat.zero_lt_succ 0) hn) hcard).elim
  · obtain ⟨j, _, hj⟩ := hmiss
    refine ⟨j, native_eq_of_subset_card_le ?_ ?_⟩
    · intro i hi
      apply (member_coSingleton j i).mpr
      intro e
      exact hj (e ▸ hi)
    · exact Nat.le_of_eq ((card_erase_univ j).trans hB.symm)

lemma erase_univ_injective : Function.Injective (coSingleton (n := n)) := by
  intro i j h
  by_cases e : i = j
  · exact e
  · have hm : Member i (coSingleton j) := (member_coSingleton j i).mpr e
    rw [← h] at hm
    exact ((member_coSingleton i i).mp hm rfl).elim

lemma compat_erase_iff (hn : 3 ≤ n) {A : Finset (Fin n)} (hA : IsCl A)
    (hA' : A.card ≤ n - 2) (i : Fin n) : Compat A (coSingleton i) ↔ ¬ Member i A := by
  constructor
  · rintro (h | h | h)
    · intro hi
      have hs : Included A (singletonCluster i) := by
        intro x hx
        apply (member_singleton i x).mpr
        by_cases e : x = i
        · exact e
        · exact (h x hx ((member_coSingleton i x).mpr e)).elim
      have hc := native_card_le hs
      rw [card_singleton] at hc
      have := hA.1
      omega
    · intro hi
      exact (member_coSingleton i i).mp (h i hi) rfl
    · have hc := native_card_le h
      rw [card_erase_univ] at hc
      omega
  · intro hi
    right; left
    intro x hx
    apply (member_coSingleton i x).mpr
    intro e
    exact hi (e ▸ hx)

lemma isCl_erase (hn : 3 ≤ n) (i : Fin n) : IsCl (coSingleton i) := by
  constructor
  · rw [card_erase_univ]
    exact Nat.le_sub_of_add_le hn
  · rw [card_erase_univ]
    exact Nat.sub_lt_of_pos_le (Nat.zero_lt_succ 0)
      (Nat.le_trans (Nat.succ_le_succ (Nat.zero_le 2)) hn)

private theorem native_mem_map {A : Finset (Fin n)} {f : Fin n ↪ Fin n} {j : Fin n} :
    Member j (A.map f) ↔ ∃ i, Member i A ∧ f i = j :=
  Multiset.mem_map

private theorem native_card_map (A : Finset (Fin n)) (f : Fin n ↪ Fin n) :
    (A.map f).card = A.card :=
  Multiset.card_map f A.val

private theorem native_mem_map_equiv {A : Finset (Fin n)} (σ : Equiv.Perm (Fin n))
    (j : Fin n) : Member j (A.map σ.toEmbedding) ↔ Member (σ.symm j) A := by
  constructor
  · intro h
    obtain ⟨i, hi, e⟩ := native_mem_map.mp h
    change σ i = j at e
    rw [← e, Equiv.symm_apply_apply]
    exact hi
  · intro h
    exact native_mem_map.mpr ⟨σ.symm j, h, σ.apply_symm_apply j⟩

private theorem native_map_coSingleton (σ : Equiv.Perm (Fin n)) (i : Fin n) :
    (coSingleton i).map σ.toEmbedding = coSingleton (σ i) := by
  apply native_set_ext
  intro j
  rw [native_mem_map_equiv, member_coSingleton, member_coSingleton]
  constructor
  · intro h e
    apply h
    have he := congrArg σ.symm e
    simpa only [Equiv.symm_apply_apply] using he
  · intro h e
    apply h
    have he := congrArg σ e
    simpa only [Equiv.apply_symm_apply] using he

/-- The only possible action on proper clusters, once cardinality and the
co-singleton incidence relation are preserved. Inverses are obtained by finite
existential elimination, not by an arbitrary bijective-map inverse. -/
theorem relabeling_of_compat (hn : 3 ≤ n) (π : Finset (Fin n) → Finset (Fin n))
    (hcl : ∀ A, IsCl A → IsCl (π A)) (hcard : ∀ A, IsCl A → (π A).card = A.card)
    (hinj : ∀ A B, IsCl A → IsCl B → π A = π B → A = B)
    (hcomp : ∀ A, IsCl A → ∀ i : Fin n,
      (Compat (π A) (π (coSingleton i)) ↔ Compat A (coSingleton i))) :
    ∃ σ : Equiv.Perm (Fin n), ∀ A, IsCl A → π A = A.map σ.toEmbedding := by
  have he : ∀ i : Fin n, ∃ j, π (coSingleton i) = coSingleton j := fun i =>
    eq_erase_of_card (by rw [hcard _ (isCl_erase hn i), card_erase_univ]) (by omega)
  obtain ⟨τ, hτ⟩ := finiteWitnesses n he
  have hτinj : Function.Injective τ := by
    intro i j e
    apply erase_univ_injective
    apply hinj _ _ (isCl_erase hn i) (isCl_erase hn j)
    rw [hτ i, hτ j, e]
  let emb : Fin n ↪ Fin n := ⟨τ, hτinj⟩
  have hall : (finUniverse n).map emb = finUniverse n := by
    apply native_eq_of_subset_card_le (fun i _ => member_universe i)
    rw [native_card_map]
  have hs : ∀ j, ∃ i, τ i = j := by
    intro j
    have hj : Member j ((finUniverse n).map emb) := hall.symm ▸ member_universe j
    obtain ⟨i, _, hi⟩ := native_mem_map.mp hj
    exact ⟨i, hi⟩
  obtain ⟨υ, hυ⟩ := finiteWitnesses n hs
  let σ : Equiv.Perm (Fin n) := {
    toFun := τ
    invFun := υ
    left_inv := fun i => hτinj (hυ (τ i))
    right_inv := hυ }
  have hσ : ∀ i, σ i = τ i := fun i => rfl
  refine ⟨σ, fun A hA => ?_⟩
  by_cases hbig : A.card = n - 1
  · obtain ⟨i, rfl⟩ := eq_erase_of_card hbig (by omega)
    rw [hτ i, native_map_coSingleton, hσ i]
  · have hA' : A.card ≤ n - 2 := by have := hA.2; omega
    have hπA := hcl A hA
    have hπA' : (π A).card ≤ n - 2 := by rw [hcard A hA]; exact hA'
    apply native_set_ext
    intro j
    rw [native_mem_map_equiv]
    have e1 := compat_erase_iff hn hπA hπA' j
    have e2 := compat_erase_iff hn hA hA' (σ.symm j)
    have e3 := hcomp A hA (σ.symm j)
    rw [hτ, ← hσ, Equiv.apply_symm_apply] at e3
    constructor
    · intro hj
      by_cases hm : Member (σ.symm j) A
      · exact hm
      · exact ((e1.1 (e3.2 (e2.2 hm))) hj).elim
    · intro hj
      by_cases hm : Member j (π A)
      · exact hm
      · exact ((e2.1 (e3.1 (e1.2 hm))) hj).elim

/-- Uniqueness is tested on just the n co-singletons. -/
theorem relabeling_unique (hn : 3 ≤ n) (π : Finset (Fin n) → Finset (Fin n))
    (σ τ : Equiv.Perm (Fin n))
    (hσ : ∀ A, IsCl A → π A = A.map σ.toEmbedding)
    (hτ : ∀ A, IsCl A → π A = A.map τ.toEmbedding) : σ = τ := by
  apply Equiv.ext
  intro i
  have e := (hσ _ (isCl_erase hn i)).symm.trans (hτ _ (isCl_erase hn i))
  rw [native_map_coSingleton, native_map_coSingleton] at e
  exact erase_univ_injective e

end PhiMeans.ChoiceFree.TreeClusters
