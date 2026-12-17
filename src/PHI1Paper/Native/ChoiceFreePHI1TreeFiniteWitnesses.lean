module

public import PHI1ACFree.Native.ChoiceFreePHI1TreeClusterRays
@[expose] public section

/-! # Finite simultaneous witnesses for actual leaf subsets

The domain consists of the finitely many subsets of `Fin n`.  Its explicit
Boolean-vector enumeration is used inside a proposition-valued induction.  No choice
operator, infinite selection principle or classical decidable instance is
used to assemble the witnesses.
-/

namespace PhiMeans.ChoiceFree.TreeFiniteWitnesses

open TreeClusters TreeClusterGeometry

variable {n : ℕ}

private instance memberDecision (i : Fin n) (A : Finset (Fin n)) :
    Decidable (Member i A) := inferInstanceAs (Decidable (i ∈ A.val))

private theorem native_set_ext {A B : Finset (Fin n)}
    (h : ∀ i, Member i A ↔ Member i B) : A=B := by
  rcases cluster_eq_or_ne A B with he | he
  · exact he
  · rcases cluster_difference he with ⟨i,hi,hn⟩ | ⟨i,hi,hn⟩
    · exact (hn ((h i).mp hi)).elim
    · exact (hn ((h i).mpr hi)).elim

private def decideAllFin : (k : ℕ) → (P : Fin k → Prop) →
    (∀ i, Decidable (P i)) → Decidable (∀ i, P i)
  | 0, _, _ => isTrue (fun i => Fin.elim0 i)
  | k+1, P, d =>
    match d 0 with
    | isFalse h => isFalse (fun hall => h (hall 0))
    | isTrue h =>
      match decideAllFin k (fun i => P i.succ) (fun i => d i.succ) with
      | isFalse hn => isFalse (fun hall => hn (fun i => hall i.succ))
      | isTrue ht => isTrue (fun i => Fin.cases h ht i)

private def clusterDecision (A B : Finset (Fin n)) : Decidable (A=B) :=
  match decideAllFin n (fun i => Member i A ↔ Member i B) (fun _ => inferInstance) with
  | isTrue h => isTrue (native_set_ext h)
  | isFalse h => isFalse (fun he => h (fun _ => he ▸ Iff.rfl))

private local instance (priority := 2500) : DecidableEq (Finset (Fin n)) :=
  clusterDecision

private theorem listWitnesses {α β : Type*} [DecidableEq α]
    (b₀ : β) (P : α → β → Prop) (l : List α)
    (h : ∀ a, a ∈ l → ∃ b, P a b) :
    ∃ f : α → β, ∀ a, a ∈ l → P a (f a) := by
  induction l with
  | nil => exact ⟨fun _ => b₀,fun _ ha => (List.not_mem_nil ha).elim⟩
  | cons a l ih =>
    obtain ⟨b,hb⟩ := h a List.mem_cons_self
    obtain ⟨f,hf⟩ := ih (fun x hx => h x (List.mem_cons_of_mem a hx))
    refine ⟨fun x => if x=a then b else f x,?_⟩
    intro x hx
    change P x (if x=a then b else f x)
    by_cases he : x=a
    · subst x
      rw [if_pos rfl]
      exact hb
    · rw [if_neg he]
      rcases List.mem_cons.mp hx with hx | hx
      · exact (he hx).elim
      · exact hf x hx

private def bitVectors : (k : ℕ) → List (Fin k → Bool)
  | 0 => [Fin.elim0]
  | k+1 => (bitVectors k).map (Fin.cons false) ++ (bitVectors k).map (Fin.cons true)

private theorem mem_bitVectors (k : ℕ) (b : Fin k → Bool) : b ∈ bitVectors k := by
  induction k with
  | zero =>
    have he : b=Fin.elim0 := funext (fun i => Fin.elim0 i)
    rw [he]
    exact List.mem_cons_self
  | succ k ih =>
    let tail : Fin k → Bool := fun i => b i.succ
    have he : Fin.cons (b 0) tail=b := by
      funext i
      refine Fin.cases ?_ (fun _ => ?_) i
      · rfl
      · rfl
    change b ∈ (bitVectors k).map (Fin.cons false) ++ (bitVectors k).map (Fin.cons true)
    cases hb : b 0 with
    | false =>
      apply List.mem_append.mpr
      left
      exact List.mem_map.mpr ⟨tail,ih tail,by rw [← hb]; exact he⟩
    | true =>
      apply List.mem_append.mpr
      right
      exact List.mem_map.mpr ⟨tail,ih tail,by rw [← hb]; exact he⟩

private def subsetOfBits (b : Fin n → Bool) : Finset (Fin n) :=
  ⟨((List.finRange n).filter b : Multiset (Fin n)),
    List.Pairwise.filter b (native_nodup_finRange n)⟩

private theorem subsetOfBits_membership (A : Finset (Fin n)) :
    subsetOfBits (fun i => decide (Member i A))=A := by
  apply native_set_ext
  intro i
  change i ∈ (List.finRange n).filter (fun j => decide (Member j A)) ↔ Member i A
  constructor
  · intro h
    exact of_decide_eq_true (List.mem_filter.mp h).2
  · intro h
    exact List.mem_filter.mpr ⟨List.mem_finRange i,decide_eq_true h⟩

/-- Finitely many leaf subsets admit simultaneous existential witnesses.
The result itself is existential; it is not a selected global witness operator. -/
theorem finiteSubsetWitnesses {β : Type*} (b₀ : β)
    (P : Finset (Fin n) → β → Prop)
    (h : ∀ A, ∃ b, P A b) :
    ∃ f : Finset (Fin n) → β, ∀ A, P A (f A) := by
  let l := (bitVectors n).map (subsetOfBits (n := n))
  have hall (A : Finset (Fin n)) : A ∈ l :=
    List.mem_map.mpr ⟨fun i => decide (Member i A),
      mem_bitVectors n _,subsetOfBits_membership A⟩
  obtain ⟨f,hf⟩ := listWitnesses b₀ P l (fun A _ => h A)
  exact ⟨f,fun A => hf A (hall A)⟩

end PhiMeans.ChoiceFree.TreeFiniteWitnesses
