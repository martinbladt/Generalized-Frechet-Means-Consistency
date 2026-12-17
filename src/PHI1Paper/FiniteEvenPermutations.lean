module

public import PHI1Paper.FinitePartialPermutation
public import PHI1Paper.TreeEquivariantExistence

@[expose] public section

/-! # The alternating subgroup from finite words of transpositions

Every permutation of the labelled finite carrier is factored by finite
recursion.  The alternating subgroup consists of products of an even number
of nontrivial transpositions.  This standard definition avoids the general
library sign implementation, whose definition has a choice dependency.
-/

namespace PHI1Paper.FiniteEvenPermutations

open FinitePartialPermutation

local instance (priority := 3000) leafGroup (n : ℕ) : Group (Equiv.Perm (Fin n)) :=
  TreeEquivariantExistence.leafPermutationGroup n

abbrev Word (n : ℕ) := List (Fin n × Fin n)

def Valid {n : ℕ} (L : Word n) : Prop := ∀ p ∈ L, p.1≠p.2

def evaluate {n : ℕ} : Word n → Equiv.Perm (Fin n)
  | [] => Equiv.refl _
  | p::L => (evaluate L).trans (swap p.1 p.2)

theorem evaluate_append {n : ℕ} (L K : Word n) :
    evaluate (L++K)=(evaluate K).trans (evaluate L) := by
  induction L with
  | nil => rfl
  | cons p L ih =>
    simp only [List.cons_append,evaluate,ih]
    rfl

theorem valid_append {n : ℕ} {L K : Word n} (hL : Valid L) (hK : Valid K) :
    Valid (L++K) := by
  intro p hp
  rcases List.mem_append.mp hp with hp | hp
  · exact hL p hp
  · exact hK p hp

theorem evaluate_reverse {n : ℕ} (L : Word n) :
    evaluate L.reverse=(evaluate L).symm := by
  induction L with
  | nil => rfl
  | cons p L ih =>
    rw [List.reverse_cons,evaluate_append,ih]
    rfl

theorem valid_reverse {n : ℕ} {L : Word n} (hL : Valid L) : Valid L.reverse :=
  fun p hp => hL p (List.mem_reverse.mp hp)

def Even {n : ℕ} (σ : Equiv.Perm (Fin n)) : Prop :=
  ∃ L : Word n, Valid L ∧ L.length%2=0 ∧ evaluate L=σ

def alternating (n : ℕ) : Subgroup (Equiv.Perm (Fin n)) where
  carrier := Even
  one_mem' := ⟨[],by intro p hp; exact False.elim (List.not_mem_nil hp),rfl,rfl⟩
  mul_mem' := by
    rintro σ τ ⟨L,hL,hLe,hLσ⟩ ⟨K,hK,hKe,hKτ⟩
    refine ⟨L++K,valid_append hL hK,?_,?_⟩
    · rw [List.length_append,Nat.add_mod,hLe,hKe]
    · rw [evaluate_append,hLσ,hKτ]
      rfl
  inv_mem' := by
    rintro σ ⟨L,hL,hLe,hLσ⟩
    refine ⟨L.reverse,valid_reverse hL,?_,?_⟩
    · rwa [List.length_reverse]
    · rw [evaluate_reverse,hLσ]
      rfl

theorem swap_right {n : ℕ} (a b : Fin n) : swap a b b=a := by
  change (if b=a then b else if b=b then a else b)=a
  by_cases h : b=a
  · rw [if_pos h,h]
  · rw [if_neg h,if_pos rfl]

theorem factor_of_support {n : ℕ} (S : List (Fin n))
    (σ : Equiv.Perm (Fin n)) (hσ : ∀ x, σ x≠x → x∈S) :
    ∃ L : Word n, Valid L ∧ evaluate L=σ := by
  induction S generalizing σ with
  | nil =>
    refine ⟨[],by intro p hp; exact False.elim (List.not_mem_nil hp),?_⟩
    apply Equiv.ext
    intro x
    by_cases h : σ x=x
    · exact h.symm
    · exact False.elim (List.not_mem_nil (hσ x h))
  | cons x S ih =>
    by_cases hx : σ x=x
    · apply ih σ
      intro y hy
      apply List.mem_of_ne_of_mem _ (hσ y hy)
      intro he
      subst y
      exact hy hx
    · let τ := σ.trans (swap x (σ x))
      have ht : ∀ y, τ y≠y → y∈S := by
        intro y hy
        have hyx : y≠x := by
          intro he
          subst y
          exact hy (swap_right x (σ x))
        have hsy : σ y≠y := by
          intro he
          have hyn : y≠σ x := by
            intro he'
            exact hyx (σ.injective (he.trans he'))
          apply hy
          change swap x (σ x) (σ y)=y
          rw [he]
          exact swap_fixed hyx hyn
        exact List.mem_of_ne_of_mem hyx (hσ y hsy)
      obtain ⟨L,hL,hLt⟩ := ih τ ht
      refine ⟨(x,σ x)::L,?_,?_⟩
      · intro p hp
        rcases List.mem_cons.mp hp with hp | hp
        · subst p
          exact Ne.symm hx
        · exact hL p hp
      · rw [evaluate,hLt]
        apply Equiv.ext
        intro y
        exact swapValue_involutive x (σ x) (σ y)

theorem exists_word {n : ℕ} (σ : Equiv.Perm (Fin n)) :
    ∃ L : Word n, Valid L ∧ evaluate L=σ :=
  factor_of_support (List.finRange n) σ (fun x _ => List.mem_finRange x)

/-- A fixed nontrivial transposition corrects the parity of any odd word.
The disjunction suffices for orbit arguments and does not select a word. -/
theorem even_or_right_swap_even {n : ℕ} (σ : Equiv.Perm (Fin n))
    (a b : Fin n) (hab : a≠b) : Even σ ∨ Even ((swap a b).trans σ) := by
  obtain ⟨L,hL,hσ⟩ := exists_word σ
  by_cases he : L.length%2=0
  · exact Or.inl ⟨L,hL,he,hσ⟩
  · right
    refine ⟨L++[(a,b)],valid_append hL ?_,?_,?_⟩
    · intro p hp
      have hp' : p=(a,b) := List.mem_singleton.mp hp
      subst p
      exact hab
    · rw [List.length_append,List.length_singleton]
      omega
    · rw [evaluate_append,hσ]
      rfl

end PHI1Paper.FiniteEvenPermutations
