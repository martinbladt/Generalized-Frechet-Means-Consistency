module

public import PHI1Paper.ProperTreeSymmetry

@[expose] public section

/-! # Explicit finite extension of a partial permutation

Two indexed finite lists of distinct elements can be matched by a product
of transpositions. The proof is finite recursion inside Prop and does not
select complements, enumerate a quotient, or invoke a choice function.
-/

namespace PHI1Paper.FinitePartialPermutation

def swapValue {I : Type*} [DecidableEq I] (a b x : I) : I :=
  if x=a then b else if x=b then a else x

theorem swapValue_involutive {I : Type*} [DecidableEq I] (a b : I) :
    Function.Involutive (swapValue a b) := by
  intro x
  by_cases hx : x=a
  · subst x
    by_cases h : b=a
    · subst b
      simp only [swapValue,ite_true]
    · simp only [swapValue,ite_true,if_neg h]
  · by_cases hy : x=b
    · subst x
      simp only [swapValue,if_neg hx,ite_true]
    · simp only [swapValue,if_neg hx,if_neg hy]

def swap {I : Type*} [DecidableEq I] (a b : I) : Equiv.Perm I where
  toFun := swapValue a b
  invFun := swapValue a b
  left_inv := swapValue_involutive a b
  right_inv := swapValue_involutive a b

theorem swap_left {I : Type*} [DecidableEq I] (a b : I) : swap a b a=b := if_pos rfl

theorem swap_fixed {I : Type*} [DecidableEq I] {a b x : I}
    (hxa : x≠a) (hxb : x≠b) : swap a b x=x := by
  change (if x=a then b else if x=b then a else x)=x
  rw [if_neg hxa,if_neg hxb]

theorem exists_permutation_matching_injections
    {I : Type*} [DecidableEq I] {k : ℕ} (f g : Fin k → I)
    (hf : Function.Injective f) (hg : Function.Injective g) :
    ∃ σ : Equiv.Perm I, ∀ i, σ (f i)=g i := by
  induction k with
  | zero => exact ⟨Equiv.refl I,fun i => Fin.elim0 i⟩
  | succ k ih =>
    have hf' : Function.Injective (fun i : Fin k => f i.succ) :=
      fun i j h => Fin.succ_injective k (hf h)
    have hg' : Function.Injective (fun i : Fin k => g i.succ) :=
      fun i j h => Fin.succ_injective k (hg h)
    obtain ⟨σ,hσ⟩ := ih (fun i => f i.succ) (fun i => g i.succ) hf' hg'
    refine ⟨σ.trans (swap (σ (f 0)) (g 0)),?_⟩
    intro i
    refine Fin.cases ?_ (fun j => ?_) i
    · exact swap_left _ _
    · change swap (σ (f 0)) (g 0) (σ (f j.succ))=g j.succ
      rw [hσ j]
      apply swap_fixed
      · intro he
        have heq : σ (f j.succ)=σ (f 0) := (hσ j).trans he
        exact Fin.succ_ne_zero j (hf (σ.injective heq))
      · intro he
        exact Fin.succ_ne_zero j (hg he)

end PHI1Paper.FinitePartialPermutation
