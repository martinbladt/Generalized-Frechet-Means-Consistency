module

public import Mathlib.Logic.Function.Defs
public import Mathlib.Data.Finite.Defs

/-!
# Exact choice boundaries and finite witness assembly

This module uses only Lean's logical and finite-index primitives. It adds no
axiom and assumes no classical decision principle. The equivalence below does
not assert either equivalent principle: it identifies exactly the choice
principle encoded by unrestricted simultaneous selection of right inverses.

The finite theorem is positive: finitely many existential witnesses can be
assembled without `Classical.choice`, without assuming decidability of their
properties, and without extracting arbitrary data from `Nonempty`.
-/

@[expose] public section

namespace Lee.Constructive.ChoiceBoundary

universe u v w

/-- Every family of inhabited types admits a simultaneous choice, expressed in
`Prop`; this is a principle to be compared, not an assumed instance or axiom. -/
def IndexedChoice : Prop :=
  ∀ (I : Type u) (B : I → Type u),
    (∀ i, Nonempty (B i)) → Nonempty ((i : I) → B i)

/-- Every surjective function between types in one universe admits a section,
again expressed only as a proposition, not supplied as an axiom. -/
def AllSurjectionsSplit : Prop :=
  ∀ (A B : Type u) (f : A → B),
    (∀ b, ∃ a, f a = b) → ∃ s : B → A, ∀ b, f (s b) = b

theorem indexedChoice_of_allSurjectionsSplit
    (h : AllSurjectionsSplit.{u}) : IndexedChoice.{u} := by
  intro I B inhabited
  have onto : ∀ i : I, ∃ x : Sigma B, x.1 = i := by
    intro i
    cases inhabited i with
    | intro x => exact ⟨⟨i, x⟩, rfl⟩
  obtain ⟨s, hs⟩ := h (Sigma B) I Sigma.fst onto
  exact ⟨fun i => (hs i) ▸ (s i).2⟩

theorem allSurjectionsSplit_of_indexedChoice
    (h : IndexedChoice.{u}) : AllSurjectionsSplit.{u} := by
  intro A B f onto
  have inhabited : ∀ b : B, Nonempty {a : A // f a = b} := by
    intro b
    obtain ⟨a, ha⟩ := onto b
    exact ⟨⟨a, ha⟩⟩
  cases h B (fun b => {a : A // f a = b}) inhabited with
  | intro s => exact ⟨fun b => (s b).1, fun b => (s b).2⟩

theorem allSurjectionsSplit_iff_indexedChoice :
    AllSurjectionsSplit.{u} ↔ IndexedChoice.{u} :=
  ⟨indexedChoice_of_allSurjectionsSplit,
    allSurjectionsSplit_of_indexedChoice⟩

/-- The finite dependent-product assertion needs neither a choice axiom nor
decidable equality in any of the fibers. -/
theorem nonempty_fin_pi {n : Nat} (B : Fin n → Type u)
    (h : ∀ i, Nonempty (B i)) : Nonempty ((i : Fin n) → B i) := by
  induction n with
  | zero => exact ⟨fun i => Fin.elim0 i⟩
  | succ n ih =>
    cases h 0 with
    | intro b =>
      cases ih (fun i => B i.succ) (fun i => h i.succ) with
      | intro tail => exact ⟨Fin.cases b tail⟩

/-- A finite family of existential witnesses can be assembled inside `Prop`.
This is not a data-valued eliminator for arbitrary existential proofs. -/
theorem exists_fin_witnesses {n : Nat} (B : Fin n → Type u)
    (P : (i : Fin n) → B i → Prop)
    (h : ∀ i, ∃ b, P i b) : ∃ f : (i : Fin n) → B i, ∀ i, P i (f i) := by
  have inhabited : ∀ i, Nonempty {b : B i // P i b} := by
    intro i
    obtain ⟨b, hb⟩ := h i
    exact ⟨⟨b, hb⟩⟩
  cases nonempty_fin_pi (fun i => {b : B i // P i b}) inhabited with
  | intro f => exact ⟨fun i => (f i).1, fun i => (f i).2⟩

/-- A surjection onto a concrete finite index type has a section without
unrestricted choice. -/
theorem exists_section_fin {A : Type u} {n : Nat} (f : A → Fin n)
    (onto : ∀ i, ∃ a, f a = i) :
    ∃ s : Fin n → A, ∀ i, f (s i) = i :=
  exists_fin_witnesses (fun _ => A) (fun i a => f a = i) onto

/-- The native `Finite` hypothesis can be eliminated inside a proposition; no
chosen enumeration, decidable equality, or data-valued choice is required. -/
theorem nonempty_finite_pi {I : Type v} [Finite I] (B : I → Type u)
    (h : ∀ i, Nonempty (B i)) : Nonempty ((i : I) → B i) := by
  obtain ⟨n, ⟨e⟩⟩ := Finite.exists_equiv_fin I
  cases nonempty_fin_pi (fun j => B (e.symm j)) (fun j => h (e.symm j)) with
  | intro f => exact ⟨fun i => (e.symm_apply_apply i) ▸ f (e i)⟩

/-- Simultaneous existential witnesses over any genuinely finite index type. -/
theorem exists_finite_witnesses {I : Type v} [Finite I] (B : I → Type u)
    (P : (i : I) → B i → Prop) (h : ∀ i, ∃ b, P i b) :
    ∃ f : (i : I) → B i, ∀ i, P i (f i) := by
  have inhabited : ∀ i, Nonempty {b : B i // P i b} := by
    intro i
    obtain ⟨b, hb⟩ := h i
    exact ⟨⟨b, hb⟩⟩
  cases nonempty_finite_pi (fun i => {b : B i // P i b}) inhabited with
  | intro f => exact ⟨fun i => (f i).1, fun i => (f i).2⟩

/-- The unrestricted surjection statement has a genuine Choice-free finite
codomain case, retaining an arbitrary domain. -/
theorem exists_section_finite {A : Type u} {B : Type v} [Finite B]
    (f : A → B) (onto : Function.Surjective f) :
    ∃ s : B → A, Function.RightInverse s f :=
  exists_finite_witnesses (fun _ => A) (fun b a => f a = b) onto

/-- A finite product of surjective maps is surjective, without decidability
or a prescribed choice of preimages in any fiber. -/
theorem surjective_finite_product {I : Type w} [Finite I]
    {A : I → Type u} {B : I → Type v} (f : (i : I) → A i → B i)
    (hf : ∀ i, Function.Surjective (f i)) :
    Function.Surjective (fun a : (i : I) → A i => fun i => f i (a i)) := by
  intro b
  obtain ⟨a, ha⟩ := exists_finite_witnesses A (fun i x => f i x = b i)
    (fun i => hf i (b i))
  exact ⟨a, funext ha⟩

/-- A two-point equivalence relation that records a single proposition. -/
def propositionSetoid (P : Prop) : Setoid Bool where
  r a b := a = b ∨ P
  iseqv :=
    { refl := fun _ => Or.inl rfl
      symm := fun h => h.elim (fun h => Or.inl h.symm) Or.inr
      trans := fun h k => h.elim
        (fun h => k.elim (fun k => Or.inl (h.trans k)) Or.inr)
        (fun h => Or.inr h) }

/-- Equality of these two canonical quotient elements is exactly `P`. -/
theorem propositionSetoid_eq_iff (P : Prop) :
    Quotient.mk (propositionSetoid P) false = Quotient.mk (propositionSetoid P) true ↔ P := by
  constructor
  · intro h
    have hr : false = true ∨ P := Quotient.exact h
    exact hr.elim Bool.noConfusion (fun hp => hp)
  · intro hp
    exact Quotient.sound (Or.inr hp)

/-- Even a blanket decidability assertion for quotients of a two-point type
would imply excluded middle. This is a proved implication, not an added axiom. -/
theorem excludedMiddle_of_decidable_bool_quotients
    (h : ∀ s : Setoid Bool, Nonempty (DecidableEq (Quotient s))) :
    ∀ P : Prop, P ∨ ¬P := by
  intro P
  cases h (propositionSetoid P) with
  | intro d =>
    cases d (Quotient.mk (propositionSetoid P) false)
        (Quotient.mk (propositionSetoid P) true) with
    | isTrue he => exact Or.inl ((propositionSetoid_eq_iff P).mp he)
    | isFalse hn => exact Or.inr (fun hp => hn ((propositionSetoid_eq_iff P).mpr hp))

/-- Requiring every quotient of `Bool` to be finite in the native enumerative
sense already implies excluded middle. Thus that finiteness statement cannot
silently replace the much weaker explicit two-element surjection. -/
theorem excludedMiddle_of_finite_bool_quotients
    (h : ∀ s : Setoid Bool, Finite (Quotient s)) : ∀ P : Prop, P ∨ ¬P := by
  apply excludedMiddle_of_decidable_bool_quotients
  intro s
  let : Finite (Quotient s) := h s
  exact Finite.nonempty_decidableEq (Quotient s)

end Lee.Constructive.ChoiceBoundary
