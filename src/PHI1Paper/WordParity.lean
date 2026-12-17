module
public import PHI1Paper.FiniteEvenPermutations
public import PHI1Paper.TreePairIncidence

@[expose] public section

/-! A parity witness for the precise transposition-word definition used
by the tree development. No ambient permutation sign implementation. -/
namespace PHI1Paper.WordParity
open FinitePartialPermutation FiniteEvenPermutations
variable {n : ℕ}
set_option autoImplicit false

def crossings (a : Fin n) : List (Fin n) → Bool
  | [] => false
  | b :: L => xor (decide (b<a)) (crossings a L)

def parity : List (Fin n) → Bool
  | [] => false
  | a :: L => xor (crossings a L) (parity L)

theorem adjacent (P L : List (Fin n)) (a b : Fin n) (h : a ≠ b) :
    parity (P ++ a::b::L) = !(parity (P ++ b::a::L)) := by
  have row (x : Fin n) (Q : List (Fin n)) :
      crossings x (Q ++ a::b::L) = crossings x (Q ++ b::a::L) := by
    induction Q with
    | nil =>
      simp only [List.nil_append,crossings]
      cases decide (a<x) <;> cases decide (b<x) <;> cases crossings x L <;> rfl
    | cons y Q ih => simp only [List.cons_append,crossings,ih]
  induction P with
  | nil =>
    simp only [List.nil_append,parity,crossings]
    have he : decide (b<a) = !(decide (a<b)) := by
      rcases lt_or_gt_of_ne h with h|h
      · simp only [decide_eq_true h,decide_eq_false (not_lt_of_ge h.le)]; rfl
      · simp only [decide_eq_true h,decide_eq_false (not_lt_of_ge h.le)]; rfl
    rw [he]
    cases decide (a<b) <;> cases crossings a L <;> cases crossings b L <;> cases parity L <;> rfl
  | cons x P ih =>
    simp only [List.cons_append,parity,row x P,ih]
    cases crossings x (P ++ b::a::L) <;> cases parity (P ++ b::a::L) <;> rfl

theorem separated (P M L : List (Fin n)) (a b : Fin n) (h : a ≠ b)
    (ha : a ∉ M) (hb : b ∉ M) :
    parity (P ++ a::(M ++ b::L)) = !(parity (P ++ b::(M ++ a::L))) := by
  induction M generalizing P with
  | nil => exact adjacent P L a b h
  | cons x M ih =>
    have hax : a ≠ x := fun e => ha (List.mem_cons.mpr (.inl e))
    have hbx : b ≠ x := fun e => hb (List.mem_cons.mpr (.inl e))
    have hmid := ih (P++[x]) (fun hm => ha (List.mem_cons_of_mem _ hm))
      (fun hm => hb (List.mem_cons_of_mem _ hm))
    simp only [List.append_assoc,List.singleton_append] at hmid
    simp only [List.cons_append]
    rw [adjacent P _ a x hax,hmid,adjacent P _ b x hbx,Bool.not_not]

private theorem arranged (a b : Fin n) (h : a ≠ b) (P M L : List (Fin n))
    (nd : (P ++ a::(M ++ b::L)).Nodup) :
    parity ((P ++ a::(M ++ b::L)).map (swap a b)) = !(parity (P ++ a::(M ++ b::L))) := by
  obtain ⟨_,tailNd,pref⟩ := List.nodup_append.mp nd
  obtain ⟨na,rest⟩ := List.nodup_cons.mp tailNd
  obtain ⟨_,last,middle⟩ := List.nodup_append.mp rest
  have nb := (List.nodup_cons.mp last).1
  have fix (S : List (Fin n)) (xa : a ∉ S) (xb : b ∉ S) : S.map (swap a b) = S := by
    exact (List.map_congr_left (g := id) (l := S) (fun x hx =>
      swap_fixed (a := a) (b := b) (x := x) (fun e => xa (e ▸ hx)) (fun e => xb (e ▸ hx)))).trans (List.map_id _)
  have aM : a ∉ M := fun hx => na (List.mem_append.mpr (.inl hx))
  have bM : b ∉ M := fun hx => middle b hx b List.mem_cons_self rfl
  have aP : a ∉ P := fun hx => pref a hx a List.mem_cons_self rfl
  have bP : b ∉ P := fun hx =>
    pref b hx b (List.mem_cons_of_mem _ (List.mem_append.mpr (.inr List.mem_cons_self))) rfl
  have aL : a ∉ L := fun hx => na (List.mem_append.mpr (.inr (List.mem_cons_of_mem _ hx)))
  rw [List.map_append,fix P aP bP,List.map_cons,swap_left,List.map_append,fix M aM bM,
    List.map_cons,swap_right,fix L aL nb]
  exact separated P M L b a h.symm bM aM

theorem transposition (a b : Fin n) (h : a ≠ b) (L : List (Fin n))
    (nd : L.Nodup) (ha : a ∈ L) (hb : b ∈ L) :
    parity (L.map (swap a b)) = !(parity L) := by
  obtain ⟨P,S,rfl⟩ := List.append_of_mem ha
  rcases List.mem_append.mp hb with hP|hS
  · obtain ⟨U,M,rfl⟩ := List.append_of_mem hP
    have eq : swap a b = swap b a := by
      apply Equiv.ext
      intro x
      by_cases hx : x=a
      · subst x; rw [swap_left,swap_right]
      by_cases hy : x=b
      · subst x; rw [swap_right,swap_left]
      rw [swap_fixed hx hy,swap_fixed hy hx]
    rw [eq]
    simp only [List.append_assoc,List.cons_append] at nd ⊢
    exact arranged b a h.symm U M S nd
  · obtain ⟨M,T,rfl⟩ := List.append_of_mem ((List.mem_cons.mp hS).resolve_left h.symm)
    exact arranged a b h P M T nd

def orientation (σ : Equiv.Perm (Fin n)) := parity ((List.finRange n).map σ)

theorem flip (σ : Equiv.Perm (Fin n)) (a b : Fin n) (hab : a ≠ b) :
    orientation (σ.trans (swap a b)) = !(orientation σ) := by
  have mem (x : Fin n) : x ∈ (List.finRange n).map σ :=
    List.mem_map.mpr ⟨σ.symm x,List.mem_finRange _,σ.apply_symm_apply _⟩
  have h := transposition a b hab _ (List.Nodup.map σ.injective
    (TreePairIncidence.finRange_nodup n)) (mem a) (mem b)
  rw [List.map_map] at h
  exact h

theorem word (L : Word n) (h : Valid L) :
    orientation (evaluate L) =
      if L.length%2=0 then orientation (Equiv.refl (Fin n)) else !(orientation (Equiv.refl (Fin n))) := by
  induction L with
  | nil => rfl
  | cons p L ih =>
    rw [evaluate,flip _ _ _ (h p List.mem_cons_self),
      ih (fun x hx => h x (List.mem_cons_of_mem _ hx)),List.length_cons]
    by_cases he : L.length%2=0
    · rw [if_pos he,if_neg (by omega)]
    · rw [if_neg he,if_pos (by omega),Bool.not_not]

theorem even_preserves {σ : Equiv.Perm (Fin n)} (h : Even σ) :
    orientation σ = orientation (Equiv.refl (Fin n)) := by
  obtain ⟨L,hl,he,rfl⟩ := h
  rw [word L hl,if_pos he]

theorem swap_not_even (a b : Fin n) (h : a≠b) : ¬ Even (swap a b) := by
  intro he
  have hf := flip (Equiv.refl (Fin n)) a b h
  change orientation (swap a b) = _ at hf
  rw [even_preserves he] at hf
  cases orientation (Equiv.refl (Fin n)) <;> simp_all

end PHI1Paper.WordParity
