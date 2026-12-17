module
public import Lee.Constructive.CountableCoding
public import Lee.SymmetricPairs
public import Mathlib.Data.Set.Countable
public import Mathlib.Data.Finite.Defs
public import Mathlib.Data.Nat.Find
public import Mathlib.Data.Set.Countable
public import Mathlib.LinearAlgebra.Alternating.Basic
public import Mathlib.Topology.Bases
public meta import Lean.Elab.Tactic.Omega
set_option autoImplicit false
set_option Elab.async false

/-! Part 21: Lee.Constructive.CountableChoiceBoundary
Source SHA256: ff9160a8908c327cae42b64d20db203158d57bf43a5cb447c370aaf0e90d7d8f
-/
section LeeChoiceFreePart21





/-!
# Explicit countable-choice boundaries

No principle in this file is installed as an axiom or instance. `NatChoice`
and `CountableIndexChoice` are propositions whose consequences and relations
are proved. The latter uses injective native countability of the index type.
Its equivalence with natural-number-indexed choice is only asserted in the
explicitly stated excluded-middle context. Positive list coding and the
supplied-encoding constructions remain in `CountableCoding` and require
neither principle.

This file assumes no dependent-choice principle and makes no independence
claim. In particular, a conditional theorem here must not be reported as an
unconditional selector or unconditional countable-union theorem.
-/

@[expose] public section

namespace Lee.Constructive.CountableChoiceBoundary

universe u v w

/-- Choice for a natural-number-indexed family, asserted propositionally. -/
def NatChoice : Prop :=
  ∀ B : Nat → Type u, (∀ n, Nonempty (B n)) → Nonempty ((n : Nat) → B n)

/-- Selection for arbitrary injectively countable index types.
The first universe is the index universe and the second is the fibre universe. -/
def CountableIndexChoice : Prop :=
  ∀ (I : Type u) (B : I → Type v), Countable I →
    (∀ i, Nonempty (B i)) → Nonempty ((i : I) → B i)

/-- Every surjection onto the concrete index type `Nat` has a section. -/
def NatSurjectionsSplit : Prop :=
  ∀ (A : Type u) (q : A → Nat), Function.Surjective q →
    ∃ s : Nat → A, Function.RightInverse s q

/-- Every natural-number-indexed product of surjective maps is surjective. -/
def NatProductsSurjective : Prop :=
  ∀ (A B : Nat → Type u) (f : (n : Nat) → A n → B n),
    (∀ n, Function.Surjective (f n)) →
    Function.Surjective (fun a : (n : Nat) → A n => fun n => f n (a n))

theorem exists_nat_witnesses (hcc : NatChoice.{u}) (B : Nat → Type u)
    (P : (n : Nat) → B n → Prop) (h : ∀ n, ∃ b, P n b) :
    ∃ f : (n : Nat) → B n, ∀ n, P n (f n) := by
  have inhabited : ∀ n, Nonempty {b : B n // P n b} := by
    intro n
    obtain ⟨b, hb⟩ := h n
    exact ⟨⟨b, hb⟩⟩
  cases hcc (fun n => {b : B n // P n b}) inhabited with
  | intro f => exact ⟨fun n => (f n).1, fun n => (f n).2⟩

theorem exists_countable_witnesses (hcc : CountableIndexChoice.{u, v})
    {I : Type u} [Countable I] (B : I → Type v)
    (P : (i : I) → B i → Prop) (h : ∀ i, ∃ b, P i b) :
    ∃ f : (i : I) → B i, ∀ i, P i (f i) := by
  have inhabited : ∀ i, Nonempty {b : B i // P i b} := by
    intro i
    obtain ⟨b, hb⟩ := h i
    exact ⟨⟨b, hb⟩⟩
  cases hcc I (fun i => {b : B i // P i b}) inferInstance inhabited with
  | intro f => exact ⟨fun i => (f i).1, fun i => (f i).2⟩

theorem natSurjectionsSplit_of_natChoice (hcc : NatChoice.{u}) :
    NatSurjectionsSplit.{u} := by
  intro A q hq
  exact exists_nat_witnesses hcc (fun _ => A) (fun n a => q a = n) hq

theorem natChoice_of_natSurjectionsSplit (hsplit : NatSurjectionsSplit.{u}) :
    NatChoice.{u} := by
  intro B inhabited
  have onto : Function.Surjective (Sigma.fst : Sigma B → Nat) := by
    intro n
    cases inhabited n with
    | intro b => exact ⟨⟨n, b⟩, rfl⟩
  obtain ⟨s, hs⟩ := hsplit (Sigma B) Sigma.fst onto
  exact ⟨fun n => (hs n) ▸ (s n).2⟩

theorem natChoice_iff_natSurjectionsSplit :
    NatChoice.{u} ↔ NatSurjectionsSplit.{u} :=
  ⟨natSurjectionsSplit_of_natChoice, natChoice_of_natSurjectionsSplit⟩

/-- Countable-index choice includes Nat-indexed choice even at a larger index universe. -/
theorem natChoice_of_countableIndexChoice (hcc : CountableIndexChoice.{u, v}) :
    NatChoice.{v} := by
  intro B inhabited
  have hc : Countable (ULift.{u} Nat) :=
    ⟨⟨ULift.down, fun _ _ h => ULift.ext _ _ h⟩⟩
  cases hcc (ULift.{u} Nat) (fun n => B n.down) hc (fun n => inhabited n.down) with
  | intro f => exact ⟨fun n => f ⟨n⟩⟩

/-- The passage from injective countability to an arbitrary countable-index
selector is justified here only with an explicit excluded-middle hypothesis. -/
theorem countableIndexChoice_of_natChoice_of_excludedMiddle
    (hcc : NatChoice.{max u v}) (hem : ∀ P : Prop, P ∨ ¬P) :
    CountableIndexChoice.{u, v} := by
  intro I B hI inhabited
  obtain ⟨e, he⟩ := hI.exists_injective_nat'
  let F : Nat → Type (max u v) := fun n => (i : I) → e i = n → B i
  have hF : ∀ n, Nonempty (F n) := by
    intro n
    cases hem (∃ i : I, e i = n) with
    | inl hex =>
      obtain ⟨i, hi⟩ := hex
      cases inhabited i with
      | intro b =>
        refine ⟨fun j hj => ?_⟩
        have hji : j = i := he (hj.trans hi.symm)
        exact hji.symm ▸ b
    | inr hnot =>
      exact ⟨fun i hi => False.elim (hnot ⟨i, hi⟩)⟩
  cases hcc F hF with
  | intro f => exact ⟨fun i => f (e i) i rfl⟩

/-- For small countable index types, the two formulations agree under the
displayed classical logical principle; no such principle is asserted here. -/
theorem countableIndexChoice_iff_natChoice_of_excludedMiddle
    (hem : ∀ P : Prop, P ∨ ¬P) :
    CountableIndexChoice.{0, u} ↔ NatChoice.{u} :=
  ⟨natChoice_of_countableIndexChoice,
    fun hcc => countableIndexChoice_of_natChoice_of_excludedMiddle hcc hem⟩

theorem countableIndexChoice_of_indexedChoice
    (h : ChoiceBoundary.IndexedChoice.{u}) : CountableIndexChoice.{u, u} :=
  fun I B _ inhabited => h I B inhabited

/-- A countable product of surjections is surjective under precisely the
explicit natural-indexed choice premise used to assemble its preimages. -/
theorem surjective_nat_product (hcc : NatChoice.{u})
    {A : Nat → Type u} {B : Nat → Type v} (f : (n : Nat) → A n → B n)
    (hf : ∀ n, Function.Surjective (f n)) :
    Function.Surjective (fun a : (n : Nat) → A n => fun n => f n (a n)) := by
  intro b
  obtain ⟨a, ha⟩ := exists_nat_witnesses hcc A (fun n x => f n x = b n)
    (fun n => hf n (b n))
  exact ⟨a, funext ha⟩

theorem natProductsSurjective_of_natChoice (hcc : NatChoice.{u}) :
    NatProductsSurjective.{u} :=
  fun _ _ f hf => surjective_nat_product hcc f hf

theorem natChoice_of_natProductsSurjective (hprod : NatProductsSurjective.{u}) :
    NatChoice.{u} := by
  intro A inhabited
  let B : Nat → Type u := fun _ => PUnit
  let f : (n : Nat) → A n → B n := fun _ _ => PUnit.unit
  have hf : ∀ n, Function.Surjective (f n) := by
    intro n b
    cases inhabited n with
    | intro a =>
      cases b
      exact ⟨a, rfl⟩
  obtain ⟨a, _⟩ := hprod A B f hf (fun _ => PUnit.unit)
  exact ⟨a⟩

theorem natChoice_iff_natProductsSurjective :
    NatChoice.{u} ↔ NatProductsSurjective.{u} :=
  ⟨natProductsSurjective_of_natChoice, natChoice_of_natProductsSurjective⟩

/-- Countable Choice assembles the actual encodings needed for the dependent sum.
This is a theorem about a dependent sum, not an unrestricted image/quotient theorem. -/
theorem countable_nat_sigma (hcc : NatChoice.{u}) (A : Nat → Type u)
    (hA : ∀ n, Countable (A n)) : Countable (Sigma A) := by
  have encodings : ∀ n, Nonempty (A n ↪ Nat) := by
    intro n
    obtain ⟨e, he⟩ := (hA n).exists_injective_nat'
    exact ⟨⟨e, he⟩⟩
  cases hcc (fun n => A n ↪ Nat) encodings with
  | intro f =>
    exact CountableCoding.countable_sigma_of_encodings
      ⟨fun n => n, fun _ _ h => h⟩ f

theorem exists_section_nat (hcc : NatChoice.{u}) {A : Type u}
    (q : A → Nat) (hq : Function.Surjective q) :
    ∃ s : Nat → A, Function.RightInverse s q :=
  natSurjectionsSplit_of_natChoice hcc A q hq

theorem existsUnique_descent_nat (hcc : NatChoice.{u}) {A : Type u} {C : Type v}
    {q : A → Nat} (hq : Function.Surjective q) (f : A → C)
    (hf : ∀ a a', q a = q a' → f a = f a') :
    ∃! g : Nat → C, ∀ a, g (q a) = f a := by
  obtain ⟨s, hs⟩ := exists_section_nat hcc q hq
  exact UniqueChoiceDescent.existsUnique_descent_of_section hs f hf

theorem exists_section_countable (hcc : CountableIndexChoice.{v, u})
    {A : Type u} {B : Type v} [Countable B]
    (q : A → B) (hq : Function.Surjective q) :
    ∃ s : B → A, Function.RightInverse s q :=
  exists_countable_witnesses hcc (fun _ => A) (fun b a => q a = b) hq

theorem existsUnique_descent_countable (hcc : CountableIndexChoice.{v, u})
    {A : Type u} {B : Type v} {C : Type w} [Countable B]
    {q : A → B} (hq : Function.Surjective q) (f : A → C)
    (hf : ∀ a a', q a = q a' → f a = f a') :
    ∃! g : B → C, ∀ a, g (q a) = f a := by
  obtain ⟨s, hs⟩ := exists_section_countable hcc q hq
  exact UniqueChoiceDescent.existsUnique_descent_of_section hs f hf

end Lee.Constructive.CountableChoiceBoundary
end -- Close the original anonymous public section.
end LeeChoiceFreePart21

/-! Part 22: Lee.Topology.ChoiceFreeBasis
Source SHA256: 1719dc852c23b227fe716708d71ebcf4b13a17e9fd7b56b5a5833997a017f603
-/
section LeeChoiceFreePart22




/-!
# Explicit enumerated bases

An `EnumeratedBasis` retains an actual sequence of open sets and its local
refinement proof. It makes no selection from a separate assertion that a basis
exists. Repeated and empty basis elements are allowed.
-/

@[expose] public section

namespace Lee.Topology.ChoiceFree

open Set

universe u

variable {X : Type u} [TopologicalSpace X]

/-- A specified sequence of open sets forming a topological basis. -/
structure EnumeratedBasis (X : Type u) [TopologicalSpace X] where
  sets : Nat → Set X
  isOpen : ∀ n, IsOpen (sets n)
  exists_subset : ∀ (U : Set X), IsOpen U → ∀ x ∈ U,
    ∃ n, x ∈ sets n ∧ sets n ⊆ U

namespace EnumeratedBasis

/-- Every point belongs to an element of the supplied basis. -/
theorem exists_mem (B : EnumeratedBasis X) (x : X) : ∃ n, x ∈ B.sets n := by
  obtain ⟨n, hn, _⟩ := B.exists_subset univ isOpen_univ x (mem_univ x)
  exact ⟨n, hn⟩

/-- The supplied basis characterizes openness, without selecting a basis
neighbourhood simultaneously for all points. -/
theorem isOpen_iff (B : EnumeratedBasis X) (U : Set X) :
    IsOpen U ↔ ∀ x ∈ U, ∃ n, x ∈ B.sets n ∧ B.sets n ⊆ U := by
  constructor
  · exact B.exists_subset U
  · intro h
    apply isOpen_of_open_neighborhoods
    intro x hx
    obtain ⟨n, hn, hnU⟩ := h x hx
    exact ⟨B.sets n, B.isOpen n, hn, hnU⟩

/-- Basis neighbourhoods can be refined inside the intersection of two basis
elements, using only the two supplied membership proofs. -/
theorem exists_subset_inter (B : EnumeratedBasis X) (m n : Nat) (x : X)
    (hm : x ∈ B.sets m) (hn : x ∈ B.sets n) :
    ∃ k, x ∈ B.sets k ∧ B.sets k ⊆ B.sets m ∩ B.sets n :=
  B.exists_subset _ ((B.isOpen m).inter (B.isOpen n)) x ⟨hm, hn⟩

/-- The union of any propositionally specified subfamily of a supplied basis
is open. The predicate on indices need not be decidable. -/
theorem isOpen_selected_union (B : EnumeratedBasis X) (P : Nat → Prop) :
    IsOpen {x | ∃ n, P n ∧ x ∈ B.sets n} := by
  apply isOpen_of_open_neighborhoods
  rintro x ⟨n, hn, hx⟩
  exact ⟨B.sets n, B.isOpen n, hx, fun _ hy => ⟨n, hn, hy⟩⟩

/-- An open set is exactly the union of all supplied basis elements contained
in it. No choice of a particular refining element is made. -/
theorem eq_selected_union (B : EnumeratedBasis X) (U : Set X) (hU : IsOpen U) :
    U = {x | ∃ n, B.sets n ⊆ U ∧ x ∈ B.sets n} := by
  apply Set.ext
  intro x
  constructor
  · intro hx
    obtain ⟨n, hn, hnU⟩ := B.exists_subset U hU x hx
    exact ⟨n, hnU, hn⟩
  · rintro ⟨n, hnU, hn⟩
    exact hnU hn

end EnumeratedBasis

end Lee.Topology.ChoiceFree
end -- Close the original anonymous public section.
end LeeChoiceFreePart22

/-! Part 23: Lee.Topology.ChoiceFreePi
Source SHA256: c9e8472f9d6fcd8a1d200a618bd747f4dbed650709b8104353be6b195902aac1
-/
section LeeChoiceFreePart23






/-!
# Arbitrary dependent product topologies without Choice

Finite cylinders are represented by actual finite lists of coordinate-open
constraints. This avoids selecting finite supports, choosing neighbourhoods
globally, or assuming that the product of inhabited factors is inhabited.
The topology and every map below use the native function carrier.
-/

@[expose] public section

namespace Lee.Topology.ChoiceFree

open Set

universe u v w v'

variable {ι : Type u} {X : ι → Type v} {Z : Type w}

/-- A coordinate together with an actual open subset of that factor. -/
def PiConstraint (tX : ∀ i, TopologicalSpace (X i)) :=
  Σ i, {U : Set (X i) // (tX i).IsOpen U}

/-- The finite cylinder cut out by a list of coordinate-open constraints.
The empty list gives the whole function space. -/
def finiteCylinder {tX : ∀ i, TopologicalSpace (X i)}
    (l : List (PiConstraint tX)) : Set (∀ i, X i) :=
  List.rec univ (fun c _ S => {x | x c.1 ∈ c.2.1 ∧ x ∈ S}) l

@[simp] theorem finiteCylinder_nil (tX : ∀ i, TopologicalSpace (X i)) :
    finiteCylinder ([] : List (PiConstraint tX)) = univ := rfl

theorem mem_finiteCylinder_cons {tX : ∀ i, TopologicalSpace (X i)}
    (c : PiConstraint tX) (l : List (PiConstraint tX)) (x : ∀ i, X i) :
    x ∈ finiteCylinder (c :: l) ↔ x c.1 ∈ c.2.1 ∧ x ∈ finiteCylinder l := Iff.rfl

/-- Appending constraint lists is intersection, including repeated coordinates. -/
theorem mem_finiteCylinder_append {tX : ∀ i, TopologicalSpace (X i)}
    (l m : List (PiConstraint tX)) (x : ∀ i, X i) :
    x ∈ finiteCylinder (l ++ m) ↔
      x ∈ finiteCylinder l ∧ x ∈ finiteCylinder m := by
  induction l with
  | nil =>
    constructor
    · intro h
      exact ⟨trivial, h⟩
    · intro h
      exact h.2
  | cons c l ih =>
    constructor
    · rintro ⟨hc, hlm⟩
      obtain ⟨hl, hm⟩ := ih.1 hlm
      exact ⟨⟨hc, hl⟩, hm⟩
    · rintro ⟨⟨hc, hl⟩, hm⟩
      exact ⟨hc, ih.2 ⟨hl, hm⟩⟩

theorem finiteCylinder_append {tX : ∀ i, TopologicalSpace (X i)}
    (l m : List (PiConstraint tX)) :
    finiteCylinder (l ++ m) = finiteCylinder l ∩ finiteCylinder m := by
  apply Set.ext
  intro x
  exact mem_finiteCylinder_append l m x

/-- The product topology, constructed directly from finite-cylinder
neighbourhoods for an arbitrary dependent family. -/
@[instance_reducible]
def piTopology (tX : ∀ i, TopologicalSpace (X i)) : TopologicalSpace (∀ i, X i) where
  IsOpen U := ∀ x ∈ U, ∃ l : List (PiConstraint tX),
    x ∈ finiteCylinder l ∧ finiteCylinder l ⊆ U
  isOpen_univ := by
    intro x _
    exact ⟨[], trivial, fun _ _ => trivial⟩
  isOpen_inter := by
    intro U V hU hV x hx
    obtain ⟨l, hxl, hl⟩ := hU x hx.1
    obtain ⟨m, hxm, hm⟩ := hV x hx.2
    refine ⟨l ++ m, (mem_finiteCylinder_append l m x).2 ⟨hxl, hxm⟩, ?_⟩
    intro y hy
    obtain ⟨hyl, hym⟩ := (mem_finiteCylinder_append l m y).1 hy
    exact ⟨hl hyl, hm hym⟩
  isOpen_sUnion := by
    intro S hS x hx
    obtain ⟨U, hUS, hxU⟩ := hx
    obtain ⟨l, hxl, hl⟩ := hS U hUS x hxU
    exact ⟨l, hxl, fun y hy => ⟨U, hUS, hl hy⟩⟩

local instance instPiTopology [tX : ∀ i, TopologicalSpace (X i)] :
    TopologicalSpace (∀ i, X i) := piTopology tX

variable [tX : ∀ i, TopologicalSpace (X i)] [tZ : TopologicalSpace Z]

/-- The exact local finite-cylinder criterion defining this product topology. -/
theorem pi_isOpen_iff (U : Set (∀ i, X i)) :
    IsOpen U ↔ ∀ x ∈ U, ∃ l : List (PiConstraint tX),
      x ∈ finiteCylinder l ∧ finiteCylinder l ⊆ U := Iff.rfl

/-- Every finite cylinder is open. -/
theorem isOpen_finiteCylinder (l : List (PiConstraint tX)) :
    IsOpen (finiteCylinder l) := by
  intro x hx
  exact ⟨l, hx, fun _ hy => hy⟩

/-- Evaluation at any supplied coordinate is continuous. -/
theorem continuous_pi_eval (i : ι) : Continuous (fun x : (∀ i, X i) => x i) := by
  refine ⟨?_⟩
  intro U hU x hx
  exact ⟨[⟨i, U, hU⟩], ⟨hx, trivial⟩, fun _ hy => hy.1⟩

/-- A map into the dependent product is continuous when all its coordinate
maps are continuous. No point of the product is selected. -/
theorem continuous_pi_lift (f : Z → ∀ i, X i)
    (hf : ∀ i, Continuous (fun z => f z i)) : Continuous f := by
  have hpre : ∀ l : List (PiConstraint tX), IsOpen (f ⁻¹' finiteCylinder l) := by
    intro l
    induction l with
    | nil => exact isOpen_univ
    | cons c l ih => exact ((hf c.1).isOpen_preimage c.2.1 c.2.2).inter ih
  refine ⟨?_⟩
  intro U hU
  apply isOpen_of_open_neighborhoods
  intro z hz
  obtain ⟨l, hzl, hl⟩ := hU (f z) hz
  exact ⟨f ⁻¹' finiteCylinder l, hpre l, hzl, fun _ hy => hl hy⟩

/-- The full characteristic property for an arbitrary indexed product. -/
theorem pi_continuous_iff (f : Z → ∀ i, X i) :
    Continuous f ↔ ∀ i, Continuous (fun z => f z i) := by
  constructor
  · intro hf i
    exact (continuous_pi_eval i).comp hf
  · exact continuous_pi_lift f

/-- The characteristic property determines the product topology uniquely.
It suffices to test all source topologies on the function carrier itself. -/
theorem piTopology_unique (t : TopologicalSpace (∀ i, X i))
    (h : ∀ (tW : TopologicalSpace (∀ i, X i)) (f : (∀ i, X i) → ∀ i, X i),
      @Continuous _ _ tW t f ↔
        ∀ i, @Continuous _ _ tW (tX i) (fun x => f x i)) :
    t = piTopology tX := by
  apply topology_eq_of_continuous_id
  · apply (pi_continuous_iff id).2
    exact (h t id).1 ⟨fun _ hU => hU⟩
  · exact (h (piTopology tX) id).2 continuous_pi_eval

/-- Bundled coordinate evaluation. -/
def piEval (i : ι) : C((∀ i, X i), X i) :=
  ⟨fun x => x i, continuous_pi_eval i⟩

@[simp] theorem piEval_apply (i : ι) (x : ∀ i, X i) : piEval i x = x i := rfl

/-- The continuous map defined by an actual family of coordinate maps. -/
def piLift (f : ∀ i, C(Z, X i)) : C(Z, ∀ i, X i) :=
  ⟨fun z i => f i z, continuous_pi_lift _ (fun i => (f i).continuous)⟩

@[simp] theorem piLift_apply (f : ∀ i, C(Z, X i)) (z : Z) (i : ι) :
    piLift f z i = f i z := rfl

@[simp] theorem piEval_comp_lift (f : ∀ i, C(Z, X i)) (i : ι) :
    (piEval i).comp (piLift f) = f i := by
  apply ContinuousMap.ext
  intro z
  rfl

/-- Coordinate restrictions determine a continuous map into the product. -/
theorem piLift_unique (f : ∀ i, C(Z, X i)) (g : C(Z, ∀ i, X i))
    (h : ∀ i, (piEval i).comp g = f i) : g = piLift f := by
  apply ContinuousMap.ext
  intro z
  funext i
  exact congrArg (fun k : C(Z, X i) => k z) (h i)

/-- The characteristic property as an actual equivalence of map types. -/
def piContinuousMapEquiv : C(Z, ∀ i, X i) ≃ (∀ i, C(Z, X i)) where
  toFun f i := (piEval i).comp f
  invFun := piLift
  left_inv f := by
    apply ContinuousMap.ext
    intro z
    rfl
  right_inv f := by
    funext i
    exact piEval_comp_lift f i

/-- Existence and uniqueness retain the supplied coordinate family. -/
theorem existsUnique_piLift (f : ∀ i, C(Z, X i)) :
    ∃! g : C(Z, ∀ i, X i), ∀ i, (piEval i).comp g = f i := by
  exact ⟨piLift f, piEval_comp_lift f, fun g hg => piLift_unique f g hg⟩

section CoordinateReplacement

variable [DecidableEq ι]

/-- Replace one coordinate of an already supplied product point. No other
coordinate is chosen from an inhabitedness assertion. -/
def piReplace (x : ∀ i, X i) (i : ι) (y : X i) : ∀ j, X j :=
  fun j => if h : i = j then h ▸ y else x j

omit tX in
@[simp] theorem piReplace_same (x : ∀ i, X i) (i : ι) (y : X i) :
    piReplace x i y i = y := by
  unfold piReplace
  exact dif_pos rfl

omit tX in
theorem piReplace_ne (x : ∀ i, X i) (i j : ι) (h : i ≠ j) (y : X i) :
    piReplace x i y j = x j := by
  unfold piReplace
  exact dif_neg h

omit tX in
@[simp] theorem piReplace_self (x : ∀ i, X i) (i : ι) :
    piReplace x i (x i) = x := by
  funext j
  by_cases h : i = j
  · cases h
    exact piReplace_same x i (x i)
  · exact piReplace_ne x i j h (x i)

/-- Varying one coordinate through an existing product point is continuous. -/
theorem continuous_piReplace (x : ∀ i, X i) (i : ι) :
    Continuous (piReplace x i) := by
  apply (pi_continuous_iff _).2
  intro j
  by_cases h : i = j
  · cases h
    have heq : (fun y : X i => piReplace x i y i) = id :=
      funext (fun y => piReplace_same x i y)
    rw [heq]
    exact ⟨fun _ hU => hU⟩
  · have heq : (fun y : X i => piReplace x i y j) = fun _ => x j :=
      funext (fun y => piReplace_ne x i j h y)
    rw [heq]
    exact continuous_constant (x j)

/-- Product evaluation is open for a decidable index type. An image point
already supplies the product point used to vary one coordinate. -/
theorem isOpenMap_pi_eval_of_decidable (i : ι) :
    IsOpenMap (fun x : (∀ i, X i) => x i) := by
  intro U hU
  apply isOpen_of_open_neighborhoods
  rintro y ⟨x, hx, rfl⟩
  refine ⟨piReplace x i ⁻¹' U, (continuous_piReplace x i).isOpen_preimage U hU, ?_, ?_⟩
  · change piReplace x i (x i) ∈ U
    rw [piReplace_self]
    exact hx
  · intro y hy
    exact ⟨piReplace x i y, hy, piReplace_same x i y⟩

end CoordinateReplacement

/-- Product evaluation is open for every native finite index type. Decision
data is eliminated only inside the proposition being proved. -/
theorem isOpenMap_pi_eval_of_finite [Finite ι] (i : ι) :
    IsOpenMap (fun x : (∀ i, X i) => x i) := by
  cases Finite.nonempty_decidableEq ι with
  | intro d =>
    let : DecidableEq ι := d
    exact isOpenMap_pi_eval_of_decidable i

/-- Product evaluation is open for every native countable index type, without
Countable Choice. The existential injection is used inside Prop. -/
theorem isOpenMap_pi_eval_of_countable [Countable ι] (i : ι) :
    IsOpenMap (fun x : (∀ i, X i) => x i) := by
  obtain ⟨f, hf⟩ := Countable.exists_injective_nat ι
  let : DecidableEq ι := fun i j =>
    if h : f i = f j then isTrue (hf h)
    else isFalse (fun e => h (congrArg f e))
  exact isOpenMap_pi_eval_of_decidable i

section Maps

variable {Y : ι → Type v'} [tY : ∀ i, TopologicalSpace (Y i)]

/-- A supplied family of continuous maps gives a continuous product map. -/
def piMap (f : ∀ i, C(X i, Y i)) : C((∀ i, X i), ∀ i, Y i) :=
  piLift (fun i => (f i).comp (piEval i))

@[simp] theorem piMap_apply (f : ∀ i, C(X i, Y i)) (x : ∀ i, X i) (i : ι) :
    piMap f x i = f i (x i) := rfl

/-- A supplied family of homeomorphisms gives an explicit product
homeomorphism, with the supplied inverse maps applied coordinatewise. -/
def piHomeomorph (e : ∀ i, X i ≃ₜ Y i) : (∀ i, X i) ≃ₜ (∀ i, Y i) where
  toFun x i := e i (x i)
  invFun y i := (e i).symm (y i)
  left_inv x := funext (fun i => (e i).symm_apply_apply (x i))
  right_inv y := funext (fun i => (e i).apply_symm_apply (y i))
  continuous_toFun := continuous_pi_lift _
    (fun i => (e i).continuous.comp (continuous_pi_eval i))
  continuous_invFun := continuous_pi_lift _
    (fun i => (e i).symm.continuous.comp (continuous_pi_eval i))

@[simp] theorem piHomeomorph_apply (e : ∀ i, X i ≃ₜ Y i)
    (x : ∀ i, X i) (i : ι) : piHomeomorph e x i = e i (x i) := rfl

@[simp] theorem piHomeomorph_symm_apply (e : ∀ i, X i ≃ₜ Y i)
    (y : ∀ i, Y i) (i : ι) : (piHomeomorph e).symm y i = (e i).symm (y i) := rfl

end Maps

end Lee.Topology.ChoiceFree
end -- Close the original anonymous public section.
end LeeChoiceFreePart23

/-! Part 24: Lee.Topology.ChoiceFreePiBasis
Source SHA256: f37f71d34d52c42eb48827b751dd472ab18c28042df5db9eab4723b9e9fb4ecc
-/
section LeeChoiceFreePart24







/-!
# Explicit enumerated bases for encoded products

The inputs are an actual index encoding and an actual family of enumerated
bases. Finite lists of pairs (coordinate code, basis index) enumerate basic
product neighbourhoods. Invalid coordinate codes are simply ignored. Refining
one finite cylinder requires only finite existential elimination, never a choice
of bases or neighbourhoods over an infinite family.
-/

@[expose] public section

namespace Lee.Topology.ChoiceFree

open Set
open Lee.Constructive.CountableCoding

universe u v

variable {ι : Type u} {X : ι → Type v} [tX : ∀ i, TopologicalSpace (X i)]

local instance instPiBasisTopology : TopologicalSpace (∀ i, X i) := piTopology tX

/-- Turn a coordinate/basis-index pair into its actual open constraint. -/
def basisConstraint (B : ∀ i, EnumeratedBasis (X i)) (p : ι × Nat) :
    PiConstraint tX := ⟨p.1, (B p.1).sets p.2, (B p.1).isOpen p.2⟩

/-- The finite cylinder specified by a list of coordinate/basis-index pairs. -/
def basisCylinder (B : ∀ i, EnumeratedBasis (X i)) (l : List (ι × Nat)) :
    Set (∀ i, X i) := finiteCylinder (l.map (basisConstraint B))

@[simp] theorem basisCylinder_nil (B : ∀ i, EnumeratedBasis (X i)) :
    basisCylinder B [] = univ := rfl

theorem mem_basisCylinder_cons (B : ∀ i, EnumeratedBasis (X i))
    (p : ι × Nat) (l : List (ι × Nat)) (x : ∀ i, X i) :
    x ∈ basisCylinder B (p :: l) ↔
      x p.1 ∈ (B p.1).sets p.2 ∧ x ∈ basisCylinder B l := Iff.rfl

/-- Every cylinder from the supplied factor bases is open. -/
theorem isOpen_basisCylinder (B : ∀ i, EnumeratedBasis (X i))
    (l : List (ι × Nat)) : IsOpen (basisCylinder B l) :=
  isOpen_finiteCylinder _

/-- At any given point of a finite cylinder, only finitely many factor basis
neighbourhoods are needed. Their existential witnesses are eliminated in Prop. -/
theorem exists_basisCylinder_subset (B : ∀ i, EnumeratedBasis (X i))
    (l : List (PiConstraint tX)) (x : ∀ i, X i) (hx : x ∈ finiteCylinder l) :
    ∃ m : List (ι × Nat), x ∈ basisCylinder B m ∧
      basisCylinder B m ⊆ finiteCylinder l := by
  induction l with
  | nil => exact ⟨[], trivial, fun _ _ => trivial⟩
  | cons c l ih =>
    obtain ⟨n, hxn, hn⟩ := (B c.1).exists_subset c.2.1 c.2.2 (x c.1) hx.1
    obtain ⟨m, hxm, hm⟩ := ih hx.2
    exact ⟨(c.1, n) :: m, ⟨hxn, hxm⟩, fun _ hy => ⟨hn hy.1, hm hy.2⟩⟩

/-- Encode the coordinates of a finite basis-cylinder description. -/
def encodeBasisPairs (e : Encodable ι) (l : List (ι × Nat)) : List (Nat × Nat) :=
  l.map (fun p => (e.encode p.1, p.2))

/-- Decode a finite list into actual open constraints. An invalid coordinate
code contributes no constraint, so it needs no default point or index. -/
def decodeBasisConstraints (e : Encodable ι) (B : ∀ i, EnumeratedBasis (X i)) :
    List (Nat × Nat) → List (PiConstraint tX) :=
  List.rec [] (fun p _ previous =>
    match e.decode p.1 with
    | none => previous
    | some i => basisConstraint B (i, p.2) :: previous)

/-- Every genuine finite basis-cylinder description survives coding/decoding. -/
theorem decodeBasisConstraints_encodeBasisPairs (e : Encodable ι)
    (B : ∀ i, EnumeratedBasis (X i)) (l : List (ι × Nat)) :
    decodeBasisConstraints e B (encodeBasisPairs e l) = l.map (basisConstraint B) := by
  induction l with
  | nil => rfl
  | cons p l ih =>
    rcases p with ⟨i, n⟩
    change (match e.decode (e.encode i) with
      | none => decodeBasisConstraints e B (encodeBasisPairs e l)
      | some j => basisConstraint B (j, n) ::
          decodeBasisConstraints e B (encodeBasisPairs e l)) =
      basisConstraint B (i, n) :: l.map (basisConstraint B)
    rw [e.encodek]
    exact congrArg (List.cons (basisConstraint B (i, n))) ih

/-- An actually encoded product of spaces with supplied enumerated bases has
an explicit enumerated basis. The finite-list enumeration is proved in
`CountableCoding`; no enumeration law is assumed here. -/
def encodedPiEnumeratedBasis (e : Encodable ι) (B : ∀ i, EnumeratedBasis (X i)) :
    EnumeratedBasis (∀ i, X i) where
  sets n := finiteCylinder (decodeBasisConstraints e B (decodePairList n))
  isOpen _ := isOpen_finiteCylinder _
  exists_subset U hU x hx := by
    obtain ⟨l, hxl, hl⟩ := hU x hx
    obtain ⟨m, hxm, hm⟩ := exists_basisCylinder_subset B l x hxl
    refine ⟨encodePairList (encodeBasisPairs e m), ?_, ?_⟩
    · rw [decodePairList_encodePairList, decodeBasisConstraints_encodeBasisPairs]
      exact hxm
    · rw [decodePairList_encodePairList, decodeBasisConstraints_encodeBasisPairs]
      exact fun _ hy => hl (hm hy)

/-- The product basis is the concrete decoded finite-cylinder sequence. -/
@[simp] theorem encodedPiEnumeratedBasis_sets (e : Encodable ι)
    (B : ∀ i, EnumeratedBasis (X i)) (n : Nat) :
    (encodedPiEnumeratedBasis e B).sets n =
      finiteCylinder (decodeBasisConstraints e B (decodePairList n)) := rfl

/-- Canonical specialization to a Nat-indexed product. -/
def piEnumeratedBasis {Y : Nat → Type v} [tY : ∀ i, TopologicalSpace (Y i)]
    (B : ∀ i, EnumeratedBasis (Y i)) :
    @EnumeratedBasis (∀ i, Y i) (piTopology tY) :=
  encodedPiEnumeratedBasis natEncodable B

/-- Canonical specialization to a finite product, including the empty product. -/
def finitePiEnumeratedBasis {n : Nat} {Y : Fin n → Type v}
    [tY : ∀ i, TopologicalSpace (Y i)] (B : ∀ i, EnumeratedBasis (Y i)) :
    @EnumeratedBasis (∀ i, Y i) (piTopology tY) :=
  encodedPiEnumeratedBasis (finEncodable n) B

/-- For a concrete finite product, pointwise existence of enumerated bases is
enough. The finite family is assembled within Prop by the earlier finite-choice
theorem, so neither supplied simultaneous data nor Countable Choice is needed. -/
theorem nonempty_finitePiEnumeratedBasis {n : Nat} {Y : Fin n → Type v}
    [tY : ∀ i, TopologicalSpace (Y i)]
    (h : ∀ i, Nonempty (EnumeratedBasis (Y i))) :
    Nonempty (@EnumeratedBasis (∀ i, Y i) (piTopology tY)) := by
  cases Lee.Constructive.ChoiceBoundary.nonempty_fin_pi
      (fun i => EnumeratedBasis (Y i)) h with
  | intro B => exact ⟨finitePiEnumeratedBasis B⟩

/-- The same existence theorem for every native finite index type. The finite
equivalence and the family of bases are both eliminated only inside Prop. -/
theorem nonempty_piEnumeratedBasis_of_finite [Finite ι]
    (h : ∀ i, Nonempty (EnumeratedBasis (X i))) :
    Nonempty (EnumeratedBasis (∀ i, X i)) := by
  obtain ⟨n, ⟨e⟩⟩ := Finite.exists_equiv_fin ι
  cases Lee.Constructive.ChoiceBoundary.nonempty_finite_pi
      (fun i => EnumeratedBasis (X i)) h with
  | intro B => exact ⟨encodedPiEnumeratedBasis (equivEncodable e (finEncodable n)) B⟩

end Lee.Topology.ChoiceFree
end -- Close the original anonymous public section.
end LeeChoiceFreePart24

/-! Part 25: Lee.Topology.ChoiceFreePiSubspace
Source SHA256: 01203ad46b81fab10b04d03d390a32a5070a74165c596fba8960991dd9bc15a3
-/
section LeeChoiceFreePart25





/-!
# Products of subspaces and coordinate slices without Choice

The product-of-subspaces homeomorphism works for arbitrary dependent families.
A coordinate slice is built from actual points of the other factors, exactly
as in Lee ITM 3.31(b); no point of the varying factor is assumed to exist.
The direct slice construction uses decidable index equality. Its existence
also follows propositionally for native finite or countable index types.
-/

@[expose] public section

namespace Lee.Topology.ChoiceFree

open Set

universe u v

local instance instPiSubspacePi {ι : Type*} {X : ι → Type*}
    [tX : ∀ i, TopologicalSpace (X i)] : TopologicalSpace (∀ i, X i) := piTopology tX

local instance instPiSubspaceSubtype {A : Type*} [TopologicalSpace A] (S : Set A) :
    TopologicalSpace S := subspaceTopology S

variable {ι : Type u} {X : ι → Type v} [tX : ∀ i, TopologicalSpace (X i)]

/-- The arbitrary product of subspaces is explicitly homeomorphic to its
canonical realization as a subspace of the ambient product. -/
def piSubspaceHomeomorph (S : ∀ i, Set (X i)) :
    @Homeomorph (∀ i, S i) {x : (∀ i, X i) // ∀ i, x i ∈ S i}
      (piTopology (fun i => subspaceTopology (S i)))
      (@subspaceTopology (∀ i, X i) (piTopology tX) {x | ∀ i, x i ∈ S i}) where
  toFun x := ⟨fun i => (x i).val, fun i => (x i).property⟩
  invFun x i := ⟨x.val i, x.property i⟩
  left_inv _ := rfl
  right_inv _ := rfl
  continuous_toFun := by
    apply (subspace_continuous_iff {x : (∀ i, X i) | ∀ i, x i ∈ S i} _).2
    apply (pi_continuous_iff _).2
    intro i
    exact (subspaceInclusion (S i)).continuous.comp (continuous_pi_eval i)
  continuous_invFun := by
    apply (pi_continuous_iff _).2
    intro i
    apply (subspace_continuous_iff (S i) _).2
    exact (continuous_pi_eval i).comp
      (subspaceInclusion {x : (∀ i, X i) | ∀ i, x i ∈ S i}).continuous

@[simp] theorem piSubspaceHomeomorph_apply_val (S : ∀ i, Set (X i))
    (x : ∀ i, S i) (i : ι) : (piSubspaceHomeomorph S x).val i = (x i).val := rfl

@[simp] theorem piSubspaceHomeomorph_symm_apply_val (S : ∀ i, Set (X i))
    (x : {x : (∀ i, X i) // ∀ i, x i ∈ S i}) (i : ι) :
    ((piSubspaceHomeomorph S).symm x i).val = x.val i := rfl

/-- The slice determined by actual points in every coordinate other than `i`.
There is no inhabitedness assumption on `X i`. -/
def piSlice (i : ι) (other : ∀ j, i ≠ j → X j) : Set (∀ j, X j) :=
  {x | ∀ j (h : i ≠ j), x j = other j h}

section DecidableSlices

variable [DecidableEq ι]

/-- Insert a varying coordinate into the actual supplied other coordinates. -/
def piInsert (i : ι) (other : ∀ j, i ≠ j → X j) (y : X i) : ∀ j, X j :=
  fun j => if h : i = j then h ▸ y else other j h

omit tX in
@[simp] theorem piInsert_same (i : ι) (other : ∀ j, i ≠ j → X j) (y : X i) :
    piInsert i other y i = y := by
  unfold piInsert
  exact dif_pos rfl

omit tX in
theorem piInsert_ne (i : ι) (other : ∀ j, i ≠ j → X j)
    (j : ι) (h : i ≠ j) (y : X i) : piInsert i other y j = other j h := by
  unfold piInsert
  exact dif_neg h

omit tX in
/-- The varying coordinate gives an explicit left inverse to insertion. -/
theorem piInsert_injective (i : ι) (other : ∀ j, i ≠ j → X j) :
    Function.Injective (piInsert i other) := by
  intro y z h
  have heq := congrArg (fun x : (∀ j, X j) => x i) h
  exact (piInsert_same i other y).symm.trans (heq.trans (piInsert_same i other z))

/-- Coordinate insertion is continuous: its coordinate maps are either the
identity or a supplied constant. -/
theorem continuous_piInsert (i : ι) (other : ∀ j, i ≠ j → X j) :
    Continuous (piInsert i other) := by
  apply (pi_continuous_iff _).2
  intro j
  by_cases h : i = j
  · cases h
    have heq : (fun y : X i => piInsert i other y i) = id :=
      funext (fun y => piInsert_same i other y)
    rw [heq]
    exact ⟨fun _ hU => hU⟩
  · have heq : (fun y : X i => piInsert i other y j) = fun _ => other j h :=
      funext (fun y => piInsert_ne i other j h y)
    rw [heq]
    exact continuous_constant (other j h)

/-- The topology induced on a coordinate slice is exactly the original factor
topology. Together with injectivity this is the topological embedding property. -/
theorem piInsert_induced (i : ι) (other : ∀ j, i ≠ j → X j) :
    tX i = inducedTopology (piInsert i other) (piTopology tX) := by
  apply TopologicalSpace.ext
  funext U
  apply propext
  constructor
  · intro hU
    refine ⟨(fun x : (∀ j, X j) => x i) ⁻¹' U,
      (continuous_pi_eval i).isOpen_preimage U hU, ?_⟩
    apply Set.ext
    intro y
    change piInsert i other y i ∈ U ↔ y ∈ U
    rw [piInsert_same]
  · rintro ⟨V, hV, rfl⟩
    exact (continuous_piInsert i other).isOpen_preimage V hV

/-- A factor is explicitly homeomorphic to its slice as an actual subspace.
The supplied off-coordinate family permits empty varying factors. -/
def piSliceHomeomorph (i : ι) (other : ∀ j, i ≠ j → X j) :
    @Homeomorph (X i) (piSlice i other) (tX i)
      (@subspaceTopology (∀ j, X j) (piTopology tX) (piSlice i other)) where
  toFun y := ⟨piInsert i other y, fun j h => piInsert_ne i other j h y⟩
  invFun x := x.val i
  left_inv y := piInsert_same i other y
  right_inv x := by
    apply Subtype.ext
    funext j
    by_cases h : i = j
    · cases h
      exact piInsert_same i other (x.val i)
    · exact (piInsert_ne i other j h (x.val i)).trans (x.property j h).symm
  continuous_toFun := by
    apply (subspace_continuous_iff (piSlice i other) _).2
    exact continuous_piInsert i other
  continuous_invFun :=
    (continuous_pi_eval i).comp (subspaceInclusion (piSlice i other)).continuous

@[simp] theorem piSliceHomeomorph_apply_val (i : ι) (other : ∀ j, i ≠ j → X j)
    (y : X i) : (piSliceHomeomorph i other y).val = piInsert i other y := rfl

@[simp] theorem piSliceHomeomorph_symm_apply (i : ι) (other : ∀ j, i ≠ j → X j)
    (x : piSlice i other) : (piSliceHomeomorph i other).symm x = x.val i := rfl

end DecidableSlices

/-- For a native finite index type, slice-homeomorphism existence follows
without supplied decision data and without any choice axiom. -/
theorem nonempty_piSliceHomeomorph_of_finite [Finite ι] (i : ι)
    (other : ∀ j, i ≠ j → X j) :
    Nonempty (@Homeomorph (X i) (piSlice i other) (tX i)
      (@subspaceTopology (∀ j, X j) (piTopology tX) (piSlice i other))) := by
  cases Finite.nonempty_decidableEq ι with
  | intro d =>
    let : DecidableEq ι := d
    exact ⟨piSliceHomeomorph i other⟩

/-- The same existence assertion holds for native countable indices. The
existential injection is eliminated inside Prop; Countable Choice is not used. -/
theorem nonempty_piSliceHomeomorph_of_countable [Countable ι] (i : ι)
    (other : ∀ j, i ≠ j → X j) :
    Nonempty (@Homeomorph (X i) (piSlice i other) (tX i)
      (@subspaceTopology (∀ j, X j) (piTopology tX) (piSlice i other))) := by
  obtain ⟨f, hf⟩ := Countable.exists_injective_nat ι
  let : DecidableEq ι := fun i j =>
    if h : f i = f j then isTrue (hf h)
    else isFalse (fun e => h (congrArg f e))
  exact ⟨piSliceHomeomorph i other⟩

end Lee.Topology.ChoiceFree
end -- Close the original anonymous public section.
end LeeChoiceFreePart25

/-! Part 26: Lee.Topology.ChoiceFreeCoverRefinement
Source SHA256: bf5bb8bcac0b12756289cad440d718292c5cbd2f6fd2d89fcab30bc77b95c601
-/
section LeeChoiceFreePart26





/-!
# Countable local bases and canonical open refinements

The basis index may be any actual countable type. Restricting that index by a
proposition preserves countability by composing an injection into `Nat` with
subtype inclusion. No enumeration or selected cover member is extracted.

This gives the first-countability conclusion of Lee ITM 2.50(a), in the ordinary
open-neighbourhood formulation. For 2.50(c) it constructs the canonical countable
open refinement. Choosing a member of the original cover above every refining
basis element is a separate operation and is not assumed here.
-/

@[expose] public section

namespace Lee.Topology.ChoiceFree

open Set

universe u v w

variable {X : Type u} [TopologicalSpace X] {I : Type v}

/-- A specified indexed family of open sets with the local basis property. -/
structure IndexedBasis (I : Type v) (X : Type u) [TopologicalSpace X] where
  sets : I → Set X
  isOpen : ∀ i, IsOpen (sets i)
  exists_subset : ∀ (U : Set X), IsOpen U → ∀ x ∈ U,
    ∃ i, x ∈ sets i ∧ sets i ⊆ U

/-- A supplied enumeration gives a supplied indexed basis. -/
def EnumeratedBasis.toIndexedBasis (B : EnumeratedBasis X) : IndexedBasis Nat X where
  sets := B.sets
  isOpen := B.isOpen
  exists_subset := B.exists_subset

/-- Restriction of a countable index type; no decoding or inverse map is used. -/
theorem countable_subtype_direct [Countable I] (P : I → Prop) : Countable {i // P i} := by
  obtain ⟨e, he⟩ := Countable.exists_injective_nat I
  exact ⟨⟨fun i => e i.val, fun _ _ h => Subtype.ext (he h)⟩⟩

/-- Existence of a countable open basis, with its index universe explicit. -/
def HasCountableOpenBasis (X : Type u) [TopologicalSpace X] : Prop :=
  ∃ (I : Type v) (_B : IndexedBasis I X), Countable I

/-- The ordinary countable open-neighbourhood basis property at one point. -/
def HasCountableNeighborhoodBasis (x : X) : Prop :=
  ∃ (J : Type v) (V : J → Set X), Countable J ∧
    (∀ j, IsOpen (V j) ∧ x ∈ V j) ∧
    ∀ U, IsOpen U → x ∈ U → ∃ j, V j ⊆ U

namespace IndexedBasis

/-- Every point is contained in a member of the supplied basis. -/
theorem exists_mem (B : IndexedBasis I X) (x : X) : ∃ i, x ∈ B.sets i := by
  obtain ⟨i, hi, _⟩ := B.exists_subset univ isOpen_univ x (mem_univ x)
  exact ⟨i, hi⟩

/-- The basis criterion characterizes all open subsets. -/
theorem isOpen_iff (B : IndexedBasis I X) (U : Set X) :
    IsOpen U ↔ ∀ x ∈ U, ∃ i, x ∈ B.sets i ∧ B.sets i ⊆ U := by
  constructor
  · exact B.exists_subset U
  · intro h
    apply isOpen_of_open_neighborhoods
    intro x hx
    obtain ⟨i, hi, hiU⟩ := h x hx
    exact ⟨B.sets i, B.isOpen i, hi, hiU⟩

/-- The basis elements containing a point, with their membership proofs. -/
def NeighborhoodIndex (B : IndexedBasis I X) (x : X) := {i : I // x ∈ B.sets i}

/-- The actual local basis family uses the original open subsets. -/
def neighborhoodSets (B : IndexedBasis I X) (x : X) : B.NeighborhoodIndex x → Set X :=
  fun i => B.sets i.val

theorem neighborhoodSets_isOpen (B : IndexedBasis I X) (x : X)
    (i : B.NeighborhoodIndex x) : IsOpen (B.neighborhoodSets x i) := B.isOpen i.val

theorem mem_neighborhoodSets (B : IndexedBasis I X) (x : X)
    (i : B.NeighborhoodIndex x) : x ∈ B.neighborhoodSets x i := i.property

theorem neighborhoodIndex_countable [Countable I] (B : IndexedBasis I X) (x : X) :
    Countable (B.NeighborhoodIndex x) := countable_subtype_direct _

theorem neighborhoodSets_refine (B : IndexedBasis I X) (x : X)
    (U : Set X) (hU : IsOpen U) (hx : x ∈ U) :
    ∃ i : B.NeighborhoodIndex x, B.neighborhoodSets x i ⊆ U := by
  obtain ⟨i, hi, hiU⟩ := B.exists_subset U hU x hx
  exact ⟨⟨i, hi⟩, hiU⟩

/-- A countable global basis gives a countable local basis at every point. -/
theorem hasCountableNeighborhoodBasis [Countable I] (B : IndexedBasis I X) (x : X) :
    HasCountableNeighborhoodBasis.{u,v} x := by
  refine ⟨B.NeighborhoodIndex x, B.neighborhoodSets x,
    B.neighborhoodIndex_countable x, ?_, ?_⟩
  · intro i
    exact ⟨B.neighborhoodSets_isOpen x i, B.mem_neighborhoodSets x i⟩
  · exact B.neighborhoodSets_refine x

/-- All basis elements that fit inside at least one member of a given cover.
The proof of fitting is retained; no particular cover member is selected. -/
def RefinementIndex (B : IndexedBasis I X) (C : Set (Set X)) :=
  {i : I // ∃ U ∈ C, B.sets i ⊆ U}

/-- The canonical refinement consists of the eligible basis sets themselves. -/
def refinementSets (B : IndexedBasis I X) (C : Set (Set X)) :
    B.RefinementIndex C → Set X := fun i => B.sets i.val

theorem refinementSets_isOpen (B : IndexedBasis I X) (C : Set (Set X))
    (i : B.RefinementIndex C) : IsOpen (B.refinementSets C i) := B.isOpen i.val

theorem refinementIndex_countable [Countable I] (B : IndexedBasis I X)
    (C : Set (Set X)) : Countable (B.RefinementIndex C) := countable_subtype_direct _

theorem refinementSets_subordinate (B : IndexedBasis I X) (C : Set (Set X))
    (i : B.RefinementIndex C) : ∃ U ∈ C, B.refinementSets C i ⊆ U := i.property

/-- The canonical refinement covers every point covered by the original open
family. This also applies to a cover of a specified subset. -/
theorem refinementSets_cover_point (B : IndexedBasis I X) (C : Set (Set X))
    (hC : ∀ U ∈ C, IsOpen U) (x : X) (hx : ∃ U ∈ C, x ∈ U) :
    ∃ i : B.RefinementIndex C, x ∈ B.refinementSets C i := by
  obtain ⟨U, hUC, hxU⟩ := hx
  obtain ⟨i, hi, hiU⟩ := B.exists_subset U (hC U hUC) x hxU
  exact ⟨⟨i, U, hUC, hiU⟩, hi⟩

theorem refinementSets_covers (B : IndexedBasis I X) (C : Set (Set X))
    (hC : ∀ U ∈ C, IsOpen U) (covers : ∀ x, ∃ U ∈ C, x ∈ U) :
    ∀ x, ∃ i : B.RefinementIndex C, x ∈ B.refinementSets C i :=
  fun x => B.refinementSets_cover_point C hC x (covers x)

/-- A countable open refinement, with an actual countable index and actual
open subsets. It need not be a subfamily of the original cover. -/
theorem exists_countable_open_refinement [Countable I] (B : IndexedBasis I X)
    (C : Set (Set X)) (hC : ∀ U ∈ C, IsOpen U)
    (covers : ∀ x, ∃ U ∈ C, x ∈ U) :
    ∃ (J : Type v) (V : J → Set X), Countable J ∧
      (∀ j, IsOpen (V j)) ∧ (∀ x, ∃ j, x ∈ V j) ∧
      ∀ j, ∃ U ∈ C, V j ⊆ U := by
  exact ⟨B.RefinementIndex C, B.refinementSets C, B.refinementIndex_countable C,
    B.refinementSets_isOpen C, B.refinementSets_covers C hC covers,
    B.refinementSets_subordinate C⟩

/-- If one cover refines another, eligibility of a basis element is preserved.
The resulting map retains the basis index, so no cover-member selector occurs. -/
def refinementIndexMap (B : IndexedBasis I X) {C D : Set (Set X)}
    (hCD : ∀ U ∈ C, ∃ V ∈ D, U ⊆ V) : B.RefinementIndex C → B.RefinementIndex D :=
  fun i => ⟨i.val, by
    obtain ⟨U, hUC, hiU⟩ := i.property
    obtain ⟨V, hVD, hUV⟩ := hCD U hUC
    exact ⟨V, hVD, fun _ hx => hUV (hiU hx)⟩⟩

theorem refinementIndexMap_injective (B : IndexedBasis I X) {C D : Set (Set X)}
    (hCD : ∀ U ∈ C, ∃ V ∈ D, U ⊆ V) :
    Function.Injective (B.refinementIndexMap hCD) := by
  intro i j h
  apply Subtype.ext
  exact congrArg (fun k : B.RefinementIndex D => k.val) h

theorem refinementSets_map (B : IndexedBasis I X) {C D : Set (Set X)}
    (hCD : ∀ U ∈ C, ∃ V ∈ D, U ⊆ V) (i : B.RefinementIndex C) :
    B.refinementSets D (B.refinementIndexMap hCD i) = B.refinementSets C i := rfl

theorem refinementIndexMap_comp (B : IndexedBasis I X) {C D E : Set (Set X)}
    (hCD : ∀ U ∈ C, ∃ V ∈ D, U ⊆ V)
    (hDE : ∀ V ∈ D, ∃ W ∈ E, V ⊆ W)
    (hCE : ∀ U ∈ C, ∃ W ∈ E, U ⊆ W) (i : B.RefinementIndex C) :
    B.refinementIndexMap hDE (B.refinementIndexMap hCD i) =
      B.refinementIndexMap hCE i := Subtype.ext rfl

end IndexedBasis

/-- The first-countability conclusion needs no chosen global basis as data:
an existence proof can be eliminated inside this propositional theorem. -/
theorem hasCountableNeighborhoodBasis_of_hasCountableOpenBasis
    (h : HasCountableOpenBasis.{u,v} X) (x : X) :
    HasCountableNeighborhoodBasis.{u,v} x := by
  obtain ⟨I, B, hI⟩ := h
  let : Countable I := hI
  exact B.hasCountableNeighborhoodBasis x

theorem hasCountableOpenBasis_of_enumerated (B : EnumeratedBasis X) :
    HasCountableOpenBasis.{u,0} X := ⟨Nat, B.toIndexedBasis, inferInstance⟩

end Lee.Topology.ChoiceFree
end -- Close the original anonymous public section.
end LeeChoiceFreePart26

/-! Part 27: Lee.Topology.ChoiceFreeCountableBasis
Source SHA256: 42b9055d2e45125ffdb598843fd818b44e563505f079bc1048450c08c5095869
-/
section LeeChoiceFreePart27






/-!
# Countable bases without inverse selection

An injectively countable indexed basis gives the existence of an enumerated
basis by taking unions over natural-number code fibres. This is possible for
sets because membership is a proposition; no general decoding function for a
countable type is extracted.

For Mathlib's native `SecondCountableTopology` hypothesis, finite lists of a
countable generating subbasis give a countable indexed basis. Direct induction
on `GenerateOpen` supplies the local-refinement property. Consequently native
second-countability implies existence of an `EnumeratedBasis` without choice.
The converse native predicate and native first-countability class are not
claimed here; the latter conclusion uses the open-neighbourhood interface.
-/

@[expose] public section

namespace Lee.Topology.ChoiceFree

open Set

universe u v

variable {X : Type u} [t : TopologicalSpace X] {I : Type v}

namespace IndexedBasis

/-- Turn an injected indexed basis into an enumerated one by unions over code
fibres. Empty fibres give the empty set; no inverse or selector is used. -/
def enumeratedOfEmbedding (B : IndexedBasis I X) (e : I ↪ Nat) : EnumeratedBasis X where
  sets n := {x | ∃ i, e i = n ∧ x ∈ B.sets i}
  isOpen n := by
    apply isOpen_of_open_neighborhoods
    rintro x ⟨i, hi, hx⟩
    exact ⟨B.sets i, B.isOpen i, hx, fun _ hy => ⟨i, hi, hy⟩⟩
  exists_subset U hU x hx := by
    obtain ⟨i, hi, hiU⟩ := B.exists_subset U hU x hx
    refine ⟨e i, ⟨i, rfl, hi⟩, ?_⟩
    rintro y ⟨j, hj, hy⟩
    have hji : j = i := e.injective hj
    exact hiU (hji ▸ hy)

theorem enumeratedOfEmbedding_sets (B : IndexedBasis I X) (e : I ↪ Nat) (i : I) :
    (B.enumeratedOfEmbedding e).sets (e i) = B.sets i := by
  apply Set.ext
  intro x
  constructor
  · rintro ⟨j, hj, hx⟩
    exact e.injective hj ▸ hx
  · intro hx
    exact ⟨i, rfl, hx⟩

/-- Existence of an enumerated basis follows from injective countability of
the basis index. The existential embedding is eliminated only into `Prop`. -/
theorem nonempty_enumerated [Countable I] (B : IndexedBasis I X) :
    Nonempty (EnumeratedBasis X) := by
  obtain ⟨e, he⟩ := Countable.exists_injective_nat I
  exact ⟨B.enumeratedOfEmbedding ⟨e, he⟩⟩

end IndexedBasis

theorem nonempty_enumeratedBasis_of_hasCountableOpenBasis
    (h : HasCountableOpenBasis.{u,v} X) : Nonempty (EnumeratedBasis X) := by
  obtain ⟨I, B, hI⟩ := h
  let : Countable I := hI
  exact B.nonempty_enumerated

/-- The intersection of a finite list of sets; the empty list gives `univ`.
The list recursor is explicit, and no finite-subset selection is performed. -/
def listIntersection (A : I → Set X) : List I → Set X :=
  List.rec univ (fun i _ S => A i ∩ S)

omit t in
theorem listIntersection_nil (A : I → Set X) : listIntersection A [] = univ := rfl

omit t in
theorem listIntersection_cons (A : I → Set X) (i : I) (l : List I) :
    listIntersection A (i :: l) = A i ∩ listIntersection A l := rfl

omit t in
theorem listIntersection_append (A : I → Set X) (l k : List I) :
    listIntersection A (l ++ k) = listIntersection A l ∩ listIntersection A k := by
  induction l with
  | nil =>
    apply Set.ext
    intro x
    exact ⟨fun hx => ⟨mem_univ x, hx⟩, fun hx => hx.2⟩
  | cons i l ih =>
    change A i ∩ listIntersection A (l ++ k) =
      (A i ∩ listIntersection A l) ∩ listIntersection A k
    rw [ih]
    apply Set.ext
    intro x
    exact ⟨fun hx => ⟨⟨hx.1, hx.2.1⟩, hx.2.2⟩,
      fun hx => ⟨hx.1.1, hx.1.2, hx.2⟩⟩

theorem isOpen_listIntersection (A : I → Set X) (hA : ∀ i, IsOpen (A i))
    (l : List I) : IsOpen (listIntersection A l) := by
  induction l with
  | nil => exact isOpen_univ
  | cons i l ih => exact (hA i).inter ih

omit t in
/-- Direct induction on generated openness gives the finite-intersection
local refinement property, without filter bases or selected refinements. -/
theorem generateOpen_exists_listIntersection (b : Set (Set X))
    (U : Set X) (hU : TopologicalSpace.GenerateOpen b U) :
    ∀ x ∈ U, ∃ l : List b,
      x ∈ listIntersection (fun s : b => s.val) l ∧
        listIntersection (fun s : b => s.val) l ⊆ U := by
  induction hU with
  | basic S hS =>
    intro x hx
    exact ⟨[⟨S, hS⟩], ⟨hx, mem_univ x⟩, fun _ hy => hy.1⟩
  | univ =>
    intro x hx
    exact ⟨[], hx, fun _ hy => hy⟩
  | inter S T _ _ ihS ihT =>
    intro x hx
    obtain ⟨l, hlx, hlS⟩ := ihS x hx.1
    obtain ⟨k, hkx, hkT⟩ := ihT x hx.2
    refine ⟨l ++ k, ?_, ?_⟩
    · rw [listIntersection_append]
      exact ⟨hlx, hkx⟩
    · rw [listIntersection_append]
      exact fun _ hy => ⟨hlS hy.1, hkT hy.2⟩
  | sUnion C _ ih =>
    rintro x ⟨U, hUC, hx⟩
    obtain ⟨l, hlx, hlU⟩ := ih U hUC x hx
    exact ⟨l, hlx, fun y hy => ⟨U, hUC, hlU hy⟩⟩

/-- Every specified subbasis generates an actual basis indexed by its finite
lists. Its only hypothesis identifies the given topology with the generated one. -/
def indexedBasisOfSubbasis (b : Set (Set X)) (ht : t = TopologicalSpace.generateFrom b) :
    IndexedBasis (List b) X where
  sets := listIntersection (fun s : b => s.val)
  isOpen l := by
    apply isOpen_listIntersection
    intro s
    change t.IsOpen s.val
    rw [ht]
    exact TopologicalSpace.GenerateOpen.basic s.val s.property
  exists_subset U hU := by
    apply generateOpen_exists_listIntersection b U
    change t.IsOpen U at hU
    rw [ht] at hU
    exact hU

/-- Native countability of a generating subbasis is sufficient for the
existence of an enumerated basis. No decoding of that subbasis is assumed. -/
theorem nonempty_enumeratedBasis_of_countable_subbasis (b : Set (Set X))
    (hb : b.Countable) (ht : t = TopologicalSpace.generateFrom b) :
    Nonempty (EnumeratedBasis X) := by
  let : Countable b := hb
  let : Countable (List b) := Lee.Constructive.CountableCoding.countable_list
  exact (indexedBasisOfSubbasis b ht).nonempty_enumerated

/-- Bridge from Mathlib's native second-countability predicate. Its proof
field is eliminated only into `Prop`; no canonical basis is extracted. -/
theorem nonempty_enumeratedBasis_of_secondCountable [SecondCountableTopology X] :
    Nonempty (EnumeratedBasis X) := by
  obtain ⟨b, hb, ht⟩ := SecondCountableTopology.is_open_generated_countable (α := X)
  exact nonempty_enumeratedBasis_of_countable_subbasis b hb ht

/-- Native second-countability supplies the countable-open-basis interface
used by the canonical refinement and local-basis theorems. -/
theorem hasCountableOpenBasis_of_secondCountable [SecondCountableTopology X] :
    HasCountableOpenBasis.{u,0} X := by
  obtain ⟨B⟩ := nonempty_enumeratedBasis_of_secondCountable (X := X)
  exact hasCountableOpenBasis_of_enumerated B

/-- First-countability in the open-neighbourhood formulation follows from
native second-countability without selecting local basis elements. -/
theorem hasCountableNeighborhoodBasis_of_secondCountable [SecondCountableTopology X]
    (x : X) : HasCountableNeighborhoodBasis.{u,0} x :=
  hasCountableNeighborhoodBasis_of_hasCountableOpenBasis
    (hasCountableOpenBasis_of_secondCountable (X := X)) x

end Lee.Topology.ChoiceFree
end -- Close the original anonymous public section.
end LeeChoiceFreePart27

/-! Part 28: Lee.Topology.CountableTopologyConsequences
Source SHA256: 1c6793d17dc4e00e37be34b15a4d3d7d198348de33a1f51c3afe0c734c314e43
-/
section LeeChoiceFreePart28







/-!
# Explicit Countable-Choice consequences and supplied-data alternatives

No choice or logical principle is installed as an axiom or instance. Every
theorem using `NatChoice`, `CountableIndexChoice`, or excluded middle displays
that premise. The unconditional constructions take actual point/cover data.

The cover conclusion is an actual family of original cover members with a
countable index. We do not silently use the Choice-dependent native theorem
that an arbitrary image of a countable type is countable. Likewise the dense
conclusions provide actual dense families or sequences, not an unchecked native
`SeparableSpace` instance. The native `DenseRange` predicate is retained.
-/

@[expose] public section

namespace Lee.Topology.ChoiceFree

open Set
open Lee.Constructive.CountableChoiceBoundary

universe u v w

variable {X : Type u} [TopologicalSpace X] {I : Type v}

namespace IndexedBasis

/-- Actual original-cover data for each eligible basis element. -/
def CoverAssignment (B : IndexedBasis I X) (C : Set (Set X)) :=
  (i : B.RefinementIndex C) → {U : Set X // U ∈ C ∧ B.sets i.val ⊆ U}

/-- The selected original cover members, from supplied assignment data. -/
def selectedCover (B : IndexedBasis I X) (C : Set (Set X))
    (s : B.CoverAssignment C) : B.RefinementIndex C → Set X := fun i => (s i).val

theorem selectedCover_mem (B : IndexedBasis I X) (C : Set (Set X))
    (s : B.CoverAssignment C) (i : B.RefinementIndex C) :
    B.selectedCover C s i ∈ C := (s i).property.1

theorem refinementSets_subset_selectedCover (B : IndexedBasis I X) (C : Set (Set X))
    (s : B.CoverAssignment C) (i : B.RefinementIndex C) :
    B.refinementSets C i ⊆ B.selectedCover C s i := (s i).property.2

theorem selectedCover_isOpen (B : IndexedBasis I X) (C : Set (Set X))
    (hC : ∀ U ∈ C, IsOpen U) (s : B.CoverAssignment C) (i : B.RefinementIndex C) :
    IsOpen (B.selectedCover C s i) := hC _ (B.selectedCover_mem C s i)

/-- Supplied assignments turn the canonical refinement into a subcover. -/
theorem selectedCover_covers (B : IndexedBasis I X) (C : Set (Set X))
    (hC : ∀ U ∈ C, IsOpen U) (covers : ∀ x, ∃ U ∈ C, x ∈ U)
    (s : B.CoverAssignment C) : ∀ x, ∃ i, x ∈ B.selectedCover C s i := by
  intro x
  obtain ⟨i, hi⟩ := B.refinementSets_covers C hC covers x
  exact ⟨i, B.refinementSets_subset_selectedCover C s i hi⟩

/-- This is exactly where the explicit countable-index choice premise selects
original cover members. No global selection axiom is invoked. -/
theorem nonempty_coverAssignment_of_countableChoice [Countable I]
    (hcc : CountableIndexChoice.{v,u}) (B : IndexedBasis I X) (C : Set (Set X)) :
    Nonempty (B.CoverAssignment C) := by
  apply hcc (B.RefinementIndex C) _ (B.refinementIndex_countable C)
  intro i
  obtain ⟨U, hUC, hiU⟩ := i.property
  exact ⟨⟨U, hUC, hiU⟩⟩

/-- A countably indexed family of original cover members under the displayed
countable-choice premise. This assertion includes empty spaces and covers. -/
theorem exists_countablyIndexedSubcover_of_countableChoice [Countable I]
    (hcc : CountableIndexChoice.{v,u}) (B : IndexedBasis I X)
    (C : Set (Set X)) (hC : ∀ U ∈ C, IsOpen U)
    (covers : ∀ x, ∃ U ∈ C, x ∈ U) :
    ∃ (J : Type v) (V : J → Set X), Countable J ∧
      (∀ j, V j ∈ C) ∧ (∀ j, IsOpen (V j)) ∧ ∀ x, ∃ j, x ∈ V j := by
  cases B.nonempty_coverAssignment_of_countableChoice hcc C with
  | intro s =>
    exact ⟨B.RefinementIndex C, B.selectedCover C s, B.refinementIndex_countable C,
      B.selectedCover_mem C s, B.selectedCover_isOpen C hC s,
      B.selectedCover_covers C hC covers s⟩

/-- The indices of the nonempty basis sets, without deciding nonemptiness. -/
def NonemptyIndex (B : IndexedBasis I X) := {i : I // (B.sets i).Nonempty}

/-- Supplied points in all nonempty basis sets. -/
def PointAssignment (B : IndexedBasis I X) :=
  (i : B.NonemptyIndex) → {x : X // x ∈ B.sets i.val}

def pointFamily (B : IndexedBasis I X) (p : B.PointAssignment) : B.NonemptyIndex → X :=
  fun i => (p i).val

theorem nonemptyIndex_countable [Countable I] (B : IndexedBasis I X) :
    Countable B.NonemptyIndex := countable_subtype_direct _

/-- The actual selected point family meets every nonempty open set. -/
theorem pointFamily_meets_open (B : IndexedBasis I X) (p : B.PointAssignment)
    (U : Set X) (hU : IsOpen U) (hne : U.Nonempty) :
    ∃ i, B.pointFamily p i ∈ U := by
  obtain ⟨x, hx⟩ := hne
  obtain ⟨i, hi, hiU⟩ := B.exists_subset U hU x hx
  exact ⟨⟨i, x, hi⟩, hiU (p ⟨i, x, hi⟩).property⟩

theorem nonempty_pointAssignment_of_countableChoice [Countable I]
    (hcc : CountableIndexChoice.{v,u}) (B : IndexedBasis I X) :
    Nonempty B.PointAssignment := by
  apply hcc B.NonemptyIndex _ B.nonemptyIndex_countable
  intro i
  obtain ⟨x, hx⟩ := i.property
  exact ⟨⟨x, hx⟩⟩

end IndexedBasis

/-- The passage to native closure-based density is proved with the stated
logical principle. It uses no witness-producing choice operator. -/
theorem denseRange_of_meets_open_of_excludedMiddle {J : Type v} (f : J → X)
    (hem : ∀ P : Prop, P ∨ ¬P)
    (hmeets : ∀ U : Set X, IsOpen U → U.Nonempty → ∃ j, f j ∈ U) :
    DenseRange f := by
  intro x
  change ∀ F : Set X, (IsClosed F ∧ range f ⊆ F) → x ∈ F
  intro F hF
  cases hem (x ∈ F) with
  | inl hx => exact hx
  | inr hx =>
    obtain ⟨j, hj⟩ := hmeets Fᶜ hF.1.isOpen_compl ⟨x, hx⟩
    exact False.elim (hj (hF.2 ⟨j, rfl⟩))

/-- Countable Choice yields an actual dense family indexed by a countable type;
the excluded-middle premise is kept visible in the native density conclusion. -/
theorem IndexedBasis.exists_countablyIndexedDenseFamily_of_countableChoice [Countable I]
    (hcc : CountableIndexChoice.{v,u}) (hem : ∀ P : Prop, P ∨ ¬P)
    (B : IndexedBasis I X) :
    ∃ (J : Type v) (f : J → X), Countable J ∧ DenseRange f := by
  cases B.nonempty_pointAssignment_of_countableChoice hcc with
  | intro p =>
    exact ⟨B.NonemptyIndex, B.pointFamily p, B.nonemptyIndex_countable,
      denseRange_of_meets_open_of_excludedMiddle _ hem (B.pointFamily_meets_open p)⟩

/-- If points in the nonempty enumerated basis members are already supplied,
their sequence meets every nonempty open set without any choice premise. -/
theorem EnumeratedBasis.points_meet_open (B : EnumeratedBasis X) (p : Nat → X)
    (hp : ∀ n, (B.sets n).Nonempty → p n ∈ B.sets n)
    (U : Set X) (hU : IsOpen U) (hne : U.Nonempty) : ∃ n, p n ∈ U := by
  obtain ⟨x, hx⟩ := hne
  obtain ⟨n, hn, hnU⟩ := B.exists_subset U hU x hx
  exact ⟨n, hnU (hp n ⟨x, hn⟩)⟩

/-- A dense sequence from a supplied enumerated basis in a nonempty space.
Only Nat-indexed Countable Choice and the displayed logical principle are used. -/
theorem EnumeratedBasis.exists_dense_sequence_of_natChoice (B : EnumeratedBasis X)
    (hcc : NatChoice.{u}) (hem : ∀ P : Prop, P ∨ ¬P) (hne : Nonempty X) :
    ∃ p : Nat → X, DenseRange p := by
  cases hne with
  | intro x₀ =>
    have h : ∀ n, ∃ x : X, (B.sets n).Nonempty → x ∈ B.sets n := by
      intro n
      cases hem ((B.sets n).Nonempty) with
      | inl hB =>
        obtain ⟨x, hx⟩ := hB
        exact ⟨x, fun _ => hx⟩
      | inr hB => exact ⟨x₀, fun hx => False.elim (hB hx)⟩
    obtain ⟨p, hp⟩ := exists_nat_witnesses hcc (fun _ => X)
      (fun n x => (B.sets n).Nonempty → x ∈ B.sets n) h
    exact ⟨p, denseRange_of_meets_open_of_excludedMiddle p hem (B.points_meet_open p hp)⟩

theorem EnumeratedBasis.isEmpty_or_exists_dense_sequence_of_natChoice
    (B : EnumeratedBasis X) (hcc : NatChoice.{u}) (hem : ∀ P : Prop, P ∨ ¬P) :
    IsEmpty X ∨ ∃ p : Nat → X, DenseRange p := by
  cases hem (Nonempty X) with
  | inl h => exact Or.inr (B.exists_dense_sequence_of_natChoice hcc hem h)
  | inr h => exact Or.inl ⟨fun x => h ⟨x⟩⟩

/-- Pointwise existence of factor bases supplies a countable product basis
under precisely the Nat-indexed choice premise that assembles those bases. -/
theorem nonempty_piEnumeratedBasis_of_natChoice {Y : Nat → Type u}
    [tY : ∀ i, TopologicalSpace (Y i)] (hcc : NatChoice.{u})
    (hB : ∀ i, Nonempty (EnumeratedBasis (Y i))) :
    Nonempty (@EnumeratedBasis (∀ i, Y i) (piTopology tY)) := by
  cases hcc (fun i => EnumeratedBasis (Y i)) hB with
  | intro B => exact ⟨piEnumeratedBasis B⟩

section ContinuousDescent

variable {A : Type u} {B : Type v} {C : Type w}
variable [TopologicalSpace A] [TopologicalSpace B] [TopologicalSpace C]

/-- Continuous descent through an arbitrary countable quotient carrier, under
the explicit countable-index choice premise used to obtain its section. -/
theorem existsUnique_continuousDescent_countable [Countable B]
    (hcc : CountableIndexChoice.{v,u}) (q : A → B) (hq : Function.Surjective q)
    (hopen : ∀ U : Set B, IsOpen U ↔ IsOpen (q ⁻¹' U))
    (f : C(A, C)) (hf : ∀ a a', q a = q a' → f a = f a') :
    ∃! g : C(B, C), ∀ a, g (q a) = f a := by
  obtain ⟨s, hs⟩ := exists_section_countable hcc q hq
  refine ⟨continuousDescentOfSection q hopen s hs f hf,
    continuousDescentOfSection_comp q hopen s hs f hf, ?_⟩
  intro g hg
  exact continuousDescent_unique q hq f g _ hg
    (continuousDescentOfSection_comp q hopen s hs f hf)

end ContinuousDescent

section NatContinuousDescent

variable {A : Type u} {C : Type v}
variable [TopologicalSpace A] [TopologicalSpace C]

/-- On the concrete target Nat, Nat-indexed choice alone suffices; no
excluded-middle premise is needed for either existence or continuity. -/
theorem existsUnique_continuousDescent_nat
    (tNat : TopologicalSpace Nat) (hcc : NatChoice.{u})
    (q : A → Nat) (hq : Function.Surjective q)
    (hopen : ∀ U : Set Nat, tNat.IsOpen U ↔ IsOpen (q ⁻¹' U))
    (f : C(A, C)) (hf : ∀ a a', q a = q a' → f a = f a') :
    ∃! g : @ContinuousMap Nat C tNat inferInstance, ∀ a, g (q a) = f a := by
  let : TopologicalSpace Nat := tNat
  obtain ⟨s, hs⟩ := exists_section_nat hcc q hq
  refine ⟨continuousDescentOfSection q hopen s hs f hf,
    continuousDescentOfSection_comp q hopen s hs f hf, ?_⟩
  intro g hg
  exact continuousDescent_unique q hq f g _ hg
    (continuousDescentOfSection_comp q hopen s hs f hf)

end NatContinuousDescent

end Lee.Topology.ChoiceFree
end -- Close the original anonymous public section.
end LeeChoiceFreePart28

/-! Part 29: Lee.LinearAlgebra.ChoiceFreePermutationSign
Source SHA256: 33f5ac92f5a5648769ec7b8ba8fe0836bd06d51bdeac60dcc67af75f134e9c22
-/
section LeeChoiceFreePart29





/-!
# Choice-free signs of finite permutations

Ordered pairs are enumerated by actual finite lists. Sorting the image of an
ordered pair gives an explicit equivalence, and reindexing the list proves the
sign multiplication law. No native `Fintype`, `Finset`, or sign homomorphism is
used in the constructions or their proofs.
-/

@[expose] public section
set_option autoImplicit false
namespace Lee.ChoiceFree.PermutationSign

open Function

/-- A pair of distinct indices in the specified decreasing order. -/
def Pair (n : ℕ) := {p : Fin n × Fin n // p.2 < p.1}

/-- All lower indices paired with a specified upper index. -/
def pairWith {n : ℕ} (i : Fin n) (j : Fin i.val) : Pair n :=
  ⟨(i, ⟨j.val, Nat.lt_trans j.isLt i.isLt⟩), j.isLt⟩

theorem pairWith_injective {n : ℕ} (i : Fin n) : Injective (pairWith i) := by
  intro j k h
  apply Fin.ext
  exact congrArg (fun p : Pair n => p.val.2.val) h

/-- An explicit list of all decreasing ordered pairs. -/
def pairs (n : ℕ) : List (Pair n) :=
  (List.finRange n).flatMap fun i => (List.finRange i.val).map (pairWith i)

theorem mem_pairs {n : ℕ} (p : Pair n) : p ∈ pairs n := by
  apply List.mem_flatMap.mpr
  refine ⟨p.val.1, List.mem_finRange _, List.mem_map.mpr ?_⟩
  refine ⟨⟨p.val.2.val, p.property⟩, List.mem_finRange _, ?_⟩
  apply Subtype.ext
  apply Prod.ext
  · rfl
  · apply Fin.ext
    rfl

theorem nodup_pairs (n : ℕ) : (pairs n).Nodup := by
  rw [pairs, List.nodup_flatMap, List.pairwise_iff_getElem]
  constructor
  · intro i _
    exact (Lee.ChoiceFree.Permutations.finRangeDistinct _).map (pairWith_injective i)
  · intro i j hi hj hij p hpi hpj
    obtain ⟨a, _, ha⟩ := List.mem_map.mp hpi
    obtain ⟨b, _, hb⟩ := List.mem_map.mp hpj
    have he : (List.finRange n)[i] = (List.finRange n)[j] :=
      congrArg (fun q : Pair n => q.val.1) (ha.trans hb.symm)
    exact (Nat.ne_of_lt hij) ((Lee.ChoiceFree.Permutations.finRangeDistinct n).getElem_inj_iff.mp he)

/-- Apply a permutation and put the two distinct images back in decreasing order. -/
def act {n : ℕ} (σ : Equiv.Perm (Fin n)) (p : Pair n) : Pair n :=
  if h : σ p.val.2 < σ p.val.1 then ⟨(σ p.val.1, σ p.val.2), h⟩
  else ⟨(σ p.val.2, σ p.val.1), by
    have hn : σ p.val.1 ≠ σ p.val.2 := by
      intro he
      have hv := congrArg Fin.val (σ.injective he)
      have hp : p.val.2.val < p.val.1.val := p.property
      omega
    have hnv : (σ p.val.1).val ≠ (σ p.val.2).val := fun he => hn (Fin.ext he)
    change (σ p.val.1).val < (σ p.val.2).val
    change ¬ (σ p.val.2).val < (σ p.val.1).val at h
    omega⟩

theorem act_inverse {n : ℕ} (σ : Equiv.Perm (Fin n)) (p : Pair n) :
    act σ.symm (act σ p) = p := by
  apply Subtype.ext
  by_cases h : σ p.val.2 < σ p.val.1
  · simp only [act, h, ↓reduceDIte, Equiv.symm_apply_apply, p.property]
  · have hp : ¬ p.val.1 < p.val.2 := by
      change ¬ p.val.1.val < p.val.2.val
      have hlt : p.val.2.val < p.val.1.val := p.property
      omega
    simp only [act, h, ↓reduceDIte, Equiv.symm_apply_apply, hp]

/-- Sorting the image is an actual equivalence, with the supplied inverse permutation. -/
def pairEquiv {n : ℕ} (σ : Equiv.Perm (Fin n)) : Pair n ≃ Pair n where
  toFun := act σ
  invFun := act σ.symm
  left_inv := act_inverse σ
  right_inv := act_inverse σ.symm

/-- Multiplicative reindexing of an explicitly complete list. -/
theorem prod_reindex {A M : Type*} [CommMonoid M] (l : List A)
    (hn : l.Nodup) (hc : ∀ a, a ∈ l) (e : A ≃ A) (f : A → M) :
    (l.map (fun a => f (e a))).prod = (l.map f).prod := by
  have hp : (l.map e).Perm l := Symmetrization.list_perm_of_nodup
    (hn.map e.injective) hn (by
      intro x
      constructor
      · intro _
        exact hc x
      · intro _
        exact List.mem_map.mpr ⟨e.symm x, hc _, e.apply_symm_apply x⟩)
  have he := (hp.map f).prod_eq
  simpa only [List.map_map, Function.comp_def] using he

theorem list_prod_mul {A M : Type*} [CommMonoid M] (l : List A) (f g : A → M) :
    (l.map (fun a => f a * g a)).prod = (l.map f).prod * (l.map g).prod := by
  induction l with
  | nil => exact (one_mul 1).symm
  | cons a l ih =>
    simp only [List.map_cons, List.prod_cons, ih]
    exact mul_mul_mul_comm _ _ _ _

theorem list_prod_one {A M : Type*} [Monoid M] (l : List A) :
    (l.map (fun _ => (1 : M))).prod = 1 := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    simp only [List.map_cons, List.prod_cons, ih, one_mul]

variable {R : Type*} [CommRing R]

/-- The sign change contributed by one ordered pair. -/
def factor {n : ℕ} (σ : Equiv.Perm (Fin n)) (p : Pair n) : R :=
  if σ p.val.1 < σ p.val.2 then -1 else 1

/-- A finite permutation's sign, valued in the specified commutative ring. -/
def sign {n : ℕ} (σ : Equiv.Perm (Fin n)) : R :=
  ((pairs n).map (factor (R := R) σ)).prod

theorem factor_one {n : ℕ} (p : Pair n) : factor (R := R) (1 : Equiv.Perm (Fin n)) p = 1 := by
  apply if_neg
  change ¬ p.val.1.val < p.val.2.val
  have hlt : p.val.2.val < p.val.1.val := p.property
  omega

theorem sign_one (n : ℕ) : sign (R := R) (1 : Equiv.Perm (Fin n)) = 1 := by
  unfold sign
  have hm : (pairs n).map (factor (R := R) (1 : Equiv.Perm (Fin n))) =
      (pairs n).map (fun _ => (1 : R)) := by
    apply List.map_congr_left
    intro p _
    exact factor_one p
  rw [hm, list_prod_one]

theorem factor_square {n : ℕ} (σ : Equiv.Perm (Fin n)) (p : Pair n) :
    factor (R := R) σ p * factor (R := R) σ p = 1 := by
  unfold factor
  split <;> simp only [neg_mul_neg, one_mul]

theorem sign_square {n : ℕ} (σ : Equiv.Perm (Fin n)) :
    sign (R := R) σ * sign (R := R) σ = 1 := by
  unfold sign
  rw [← list_prod_mul]
  have hm : (pairs n).map (fun p => factor (R := R) σ p * factor (R := R) σ p) =
      (pairs n).map (fun _ => (1 : R)) := by
    apply List.map_congr_left
    intro p _
    exact factor_square σ p
  rw [hm, list_prod_one]

/-- The sign change of a composite splits after sorting the intermediate pair. -/
theorem factor_mul {n : ℕ} (σ τ : Equiv.Perm (Fin n)) (p : Pair n) :
    factor (R := R) (σ * τ) p = factor (R := R) τ p * factor (R := R) σ (act τ p) := by
  have htne : τ p.val.1 ≠ τ p.val.2 := by
    intro he
    have hv := congrArg Fin.val (τ.injective he)
    have hp : p.val.2.val < p.val.1.val := p.property
    omega
  by_cases ht : τ p.val.2 < τ p.val.1
  · have htn : ¬ τ p.val.1 < τ p.val.2 := by
      change ¬ (τ p.val.1).val < (τ p.val.2).val
      change (τ p.val.2).val < (τ p.val.1).val at ht
      omega
    simp only [factor, act, ht, htn, ↓reduceDIte, ↓reduceIte, one_mul, Equiv.Perm.mul_apply]
    rfl
  · have ht' : τ p.val.1 < τ p.val.2 := by
      have hv : (τ p.val.1).val ≠ (τ p.val.2).val := fun he => htne (Fin.ext he)
      change (τ p.val.1).val < (τ p.val.2).val
      change ¬ (τ p.val.2).val < (τ p.val.1).val at ht
      omega
    have hsne : σ (τ p.val.1) ≠ σ (τ p.val.2) := fun he => htne (σ.injective he)
    by_cases hs : σ (τ p.val.1) < σ (τ p.val.2)
    · have hsn : ¬ σ (τ p.val.2) < σ (τ p.val.1) := by
        change ¬ (σ (τ p.val.2)).val < (σ (τ p.val.1)).val
        change (σ (τ p.val.1)).val < (σ (τ p.val.2)).val at hs
        omega
      simp only [factor, act, ht, ht', Equiv.Perm.mul_apply,
        hs, hsn, ↓reduceDIte, ↓reduceIte, mul_one]
    · have hs' : σ (τ p.val.2) < σ (τ p.val.1) := by
        have hv : (σ (τ p.val.1)).val ≠ (σ (τ p.val.2)).val := fun he => hsne (Fin.ext he)
        change (σ (τ p.val.2)).val < (σ (τ p.val.1)).val
        change ¬ (σ (τ p.val.1)).val < (σ (τ p.val.2)).val at hs
        omega
      simp only [factor, act, ht, ht', Equiv.Perm.mul_apply,
        hs, hs', ↓reduceDIte, ↓reduceIte, neg_mul_neg, one_mul]

/-- Multiplicativity is proved by the explicit ordered-pair equivalence. -/
theorem sign_mul {n : ℕ} (σ τ : Equiv.Perm (Fin n)) :
    sign (R := R) (σ * τ) = sign (R := R) σ * sign (R := R) τ := by
  unfold sign
  have hm : (pairs n).map (factor (R := R) (σ * τ)) =
      (pairs n).map (fun p => factor (R := R) τ p * factor (R := R) σ (act τ p)) := by
    apply List.map_congr_left
    intro p _
    exact factor_mul σ τ p
  rw [hm, list_prod_mul]
  have hr := prod_reindex (pairs n) (nodup_pairs n) (fun p => mem_pairs p)
    (pairEquiv τ) (factor (R := R) σ)
  change ((pairs n).map (fun p => factor (R := R) σ (act τ p))).prod = _ at hr
  rw [hr]
  exact mul_comm _ _

theorem sign_inverse {n : ℕ} (σ : Equiv.Perm (Fin n)) :
    sign (R := R) σ.symm = sign (R := R) σ := by
  have he : σ * σ.symm = 1 := by
    apply Equiv.ext
    exact σ.right_inv
  have hp : sign (R := R) σ * sign (R := R) σ.symm = 1 := by
    rw [← sign_mul, he, sign_one]
  calc
    sign (R := R) σ.symm = 1 * sign (R := R) σ.symm := (one_mul _).symm
    _ = (sign (R := R) σ * sign (R := R) σ) * sign (R := R) σ.symm := by
      rw [sign_square]
    _ = sign (R := R) σ * (sign (R := R) σ * sign (R := R) σ.symm) := mul_assoc _ _ _
    _ = sign (R := R) σ := by rw [hp, mul_one]

theorem sign_conjugate {n : ℕ} (σ τ : Equiv.Perm (Fin n)) :
    sign (R := R) (σ * τ * σ.symm) = sign (R := R) τ := by
  rw [sign_mul, sign_mul, sign_inverse, mul_right_comm, sign_square, one_mul]

omit [CommRing R] in
/-- Conjugating the explicit swap gives the explicit swap of the two images. -/
theorem conjugate_swap {α : Type*} [DecidableEq α] (σ : Equiv.Perm α) (i j : α) :
    σ * Permutations.swap i j * σ.symm = Permutations.swap (σ i) (σ j) := by
  apply Equiv.ext
  intro x
  change σ (Permutations.swap i j (σ.symm x)) = Permutations.swap (σ i) (σ j) x
  by_cases hi : x = σ i
  · rw [hi, Equiv.symm_apply_apply, Permutations.swap_apply_left, Permutations.swap_apply_left]
  · by_cases hj : x = σ j
    · rw [hj, Equiv.symm_apply_apply, Permutations.swap_apply_right, Permutations.swap_apply_right]
    · have hi' : σ.symm x ≠ i := fun he => hi ((σ.apply_symm_apply x).symm.trans (congrArg σ he))
      have hj' : σ.symm x ≠ j := fun he => hj ((σ.apply_symm_apply x).symm.trans (congrArg σ he))
      rw [Permutations.swap_apply_of_ne_of_ne hi' hj', Equiv.apply_symm_apply,
        Permutations.swap_apply_of_ne_of_ne hi hj]

omit [CommRing R] in
theorem swap_comm {α : Type*} [DecidableEq α] (i j : α) :
    Permutations.swap i j = Permutations.swap j i := by
  apply Equiv.ext
  intro x
  by_cases hi : x = i
  · rw [hi, Permutations.swap_apply_left, Permutations.swap_apply_right]
  · by_cases hj : x = j
    · rw [hj, Permutations.swap_apply_right, Permutations.swap_apply_left]
    · rw [Permutations.swap_apply_of_ne_of_ne hi hj, Permutations.swap_apply_of_ne_of_ne hj hi]

omit [CommRing R] in
theorem list_prod_eq_one {A M : Type*} [Monoid M] (l : List A) (f : A → M)
    (hf : ∀ a ∈ l, f a = 1) : (l.map f).prod = 1 := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    rw [List.map_cons, List.prod_cons, hf a (List.mem_cons_self ..), one_mul]
    exact ih fun b hb => hf b (List.mem_cons_of_mem a hb)

omit [CommRing R] in
/-- A product with one specified possibly nonidentity factor. -/
theorem list_prod_single {A M : Type*} [Monoid M] (l : List A) (hn : l.Nodup)
    (a : A) (ha : a ∈ l) (f : A → M)
    (hf : ∀ b ∈ l, b ≠ a → f b = 1) : (l.map f).prod = f a := by
  induction l with
  | nil => exact False.elim (List.not_mem_nil ha)
  | cons b l ih =>
    rw [List.map_cons, List.prod_cons]
    rcases List.mem_cons.mp ha with hab | hal
    · subst b
      have htail : (l.map f).prod = 1 := list_prod_eq_one l f (by
        intro c hc
        apply hf c (List.mem_cons_of_mem a hc)
        intro he
        exact (List.nodup_cons.mp hn).1 (he ▸ hc))
      rw [htail, mul_one]
    · have hba : b ≠ a := fun he => (List.nodup_cons.mp hn).1 (he ▸ hal)
      rw [hf b (List.mem_cons_self ..) hba, one_mul]
      exact ih hn.of_cons hal (fun c hc => hf c (List.mem_cons_of_mem b hc))

/-- The unique pair whose order is reversed by interchanging zero and one. -/
def zeroOnePair (n : ℕ) : Pair (n + 2) := ⟨(1, 0), by
  change (0 : Fin (n + 2)).val < (1 : Fin (n + 2)).val
  simp only [Fin.val_zero, Fin.val_one]
  exact Nat.zero_lt_succ 0⟩

theorem factor_swap_zero_one_special (n : ℕ) :
    factor (R := R) (Permutations.swap (0 : Fin (n + 2)) 1) (zeroOnePair n) = -1 := by
  unfold factor zeroOnePair
  simp only [Permutations.swap_apply_right, Permutations.swap_apply_left]
  apply if_pos
  change (0 : Fin (n + 2)).val < (1 : Fin (n + 2)).val
  simp only [Fin.val_zero, Fin.val_one]
  exact Nat.zero_lt_succ 0

theorem factor_swap_zero_one_other (n : ℕ) (p : Pair (n + 2))
    (hp : p ≠ zeroOnePair n) :
    factor (R := R) (Permutations.swap (0 : Fin (n + 2)) 1) p = 1 := by
  have hlt : p.val.2.val < p.val.1.val := p.property
  have hhi0 : p.val.1 ≠ 0 := by
    intro he
    have hv := congrArg Fin.val he
    simp only [Fin.val_zero] at hv
    omega
  unfold factor
  by_cases hlo0 : p.val.2 = 0
  · have hhi1 : p.val.1 ≠ 1 := by
      intro he
      apply hp
      apply Subtype.ext
      exact Prod.ext he hlo0
    rw [Permutations.swap_apply_of_ne_of_ne hhi0 hhi1, hlo0, Permutations.swap_apply_left]
    apply if_neg
    change ¬ p.val.1.val < (1 : Fin (n + 2)).val
    have hv1 : p.val.1.val ≠ 1 := fun he => hhi1 (Fin.ext he)
    simp only [Fin.val_one]
    omega
  · have hhi1 : p.val.1 ≠ 1 := by
      intro he
      have hv1 := congrArg Fin.val he
      have hv0 : p.val.2.val ≠ 0 := fun h => hlo0 (Fin.ext h)
      simp only [Fin.val_one] at hv1
      omega
    rw [Permutations.swap_apply_of_ne_of_ne hhi0 hhi1]
    by_cases hlo1 : p.val.2 = 1
    · rw [hlo1, Permutations.swap_apply_right]
      apply if_neg
      change ¬ p.val.1.val < 0
      omega
    · rw [Permutations.swap_apply_of_ne_of_ne hlo0 hlo1]
      apply if_neg
      change ¬ p.val.1.val < p.val.2.val
      omega

theorem sign_swap_zero_one (n : ℕ) :
    sign (R := R) (Permutations.swap (0 : Fin (n + 2)) 1) = -1 := by
  unfold sign
  rw [list_prod_single (pairs (n + 2)) (nodup_pairs (n + 2)) (zeroOnePair n)
    (mem_pairs _) _ (fun p _ hp => factor_swap_zero_one_other n p hp)]
  exact factor_swap_zero_one_special n

/-- Every actual transposition of two distinct finite indices has sign minus one. -/
theorem sign_swap {n : ℕ} (x y : Fin n) (hxy : x ≠ y) :
    sign (R := R) (Permutations.swap x y) = -1 := by
  cases n with
  | zero => exact Fin.elim0 x
  | succ n =>
    cases n with
    | zero =>
      exact False.elim (hxy ((Fin.eq_zero x).trans (Fin.eq_zero y).symm))
    | succ n =>
      let a : Equiv.Perm (Fin (n + 2)) := Permutations.swap 0 x
      let b : Equiv.Perm (Fin (n + 2)) := Permutations.swap (a 1) y
      let q : Equiv.Perm (Fin (n + 2)) := b * a
      have ha0 : a 0 = x := Permutations.swap_apply_left 0 x
      have hx : x ≠ a 1 := by
        intro he
        have hi : (0 : Fin (n + 2)) = 1 := a.injective (ha0.trans he)
        have hv := congrArg Fin.val hi
        simp only [Fin.val_zero, Fin.val_one] at hv
        omega
      have hq0 : q 0 = x := by
        change b (a 0) = x
        rw [ha0]
        exact Permutations.swap_apply_of_ne_of_ne hx hxy
      have hq1 : q 1 = y := Permutations.swap_apply_left (a 1) y
      have he : q * Permutations.swap 0 1 * q.symm = Permutations.swap x y := by
        rw [conjugate_swap, hq0, hq1]
      rw [← he, sign_conjugate]
      exact sign_swap_zero_one n

/-- The proved sign is determined by its identity, multiplication and transposition laws. -/
theorem sign_unique {n : ℕ} (f : Equiv.Perm (Fin n) → R)
    (h1 : f 1 = 1) (hm : ∀ σ τ, f (σ * τ) = f σ * f τ)
    (hs : ∀ i j : Fin n, i ≠ j → f (Permutations.swap i j) = -1)
    (σ : Equiv.Perm (Fin n)) : f σ = sign (R := R) σ := by
  apply Symmetrization.permutation_induction (fun τ => f τ = sign (R := R) τ) ?_ ?_
    (Permutations.mem_finPermList n σ)
  · rw [h1, sign_one]
  · intro i j τ hτ
    rw [hm, sign_mul, hτ]
    by_cases hij : i = j
    · subst j
      rw [Symmetrization.swap_self, h1, sign_one]
    · rw [hs i j hij, sign_swap i j hij]

end Lee.ChoiceFree.PermutationSign
end -- Close the original anonymous public section.
end LeeChoiceFreePart29

/-! Part 30: Lee.LinearAlgebra.ChoiceFreeAlternation
Source SHA256: 8675e3c300414e243202bba6ee0d566bada4b99dd04db54f6060f3f3093c7f48
-/
section LeeChoiceFreePart30






/-!
# Choice-free alternation in every finite degree

The signed factorial average uses the proved ordered-pair sign and the proved
complete permutation list. The result is a native alternating map, with its
alternating law derived from those actual constructions.
-/

@[expose] public section
set_option autoImplicit false
namespace Lee.ChoiceFree.Alternation

open Function

variable {R V W U : Type*} [Field R]
  [AddCommGroup V] [Module R V] [AddCommGroup W] [Module R W]
  [AddCommGroup U] [Module R U]

local instance directInv : Inv R := DivisionRing.toDivInvMonoid.toInv

/-- Vanishing whenever two distinct coordinates agree. -/
def IsAlternating {n : ℕ} (a : MultilinearMap R (fun _ : Fin n => V) W) : Prop :=
  ∀ (v : Fin n → V) (i j : Fin n), v i = v j → i ≠ j → a v = 0

/-- The native alternating-map structure associated with the proved vanishing law. -/
def nativeOfAlternating {n : ℕ} (a : MultilinearMap R (fun _ : Fin n => V) W) (ha : IsAlternating a) :
    V [⋀^Fin n]→ₗ[R] W where
  toMultilinearMap := a
  map_eq_zero_of_eq' := ha

/-- Changing the sign upon each interchange of two distinct arguments. -/
def IsSkewSymmetric {n : ℕ} (a : MultilinearMap R (fun _ : Fin n => V) W) : Prop :=
  ∀ (i j : Fin n), i ≠ j → ∀ v : Fin n → V,
    a (v ∘ Permutations.swap i j) = -a v

omit [AddCommGroup V] in
theorem update_same {n : ℕ} (v : Fin n → V) (i : Fin n) : update v i (v i) = v := by
  funext k
  by_cases h : k = i
  · subst k
    exact update_self i (v i) v
  · exact update_of_ne h (v i) v

omit [AddCommGroup V] in
theorem update_commute {n : ℕ} (v : Fin n → V) (i j : Fin n) (hij : i ≠ j) (x y : V) :
    update (update v i x) j y = update (update v j y) i x := by
  funext k
  by_cases hi : k = i
  · subst k
    simp only [update_self, update_of_ne hij]
  · by_cases hj : k = j
    · subst k
      simp only [update_self, update_of_ne hij.symm]
    · simp only [update_of_ne hi, update_of_ne hj]

omit [AddCommGroup V] in
theorem comp_swap_eq_update {n : ℕ} (v : Fin n → V) (i j : Fin n) (hij : i ≠ j) :
    v ∘ Permutations.swap i j = update (update v i (v j)) j (v i) := by
  funext k
  by_cases hi : k = i
  · subst k
    simp only [Function.comp_apply, Permutations.swap_apply_left, update_of_ne hij, update_self]
  · by_cases hj : k = j
    · subst k
      simp only [Function.comp_apply, Permutations.swap_apply_right, update_self]
    · simp only [Function.comp_apply, Permutations.swap_apply_of_ne_of_ne hi hj,
        update_of_ne hi, update_of_ne hj]

/-- The usual two-coordinate expansion proves skew symmetry from diagonal vanishing. -/
theorem skew_of_alternating {n : ℕ} (a : MultilinearMap R (fun _ : Fin n => V) W) (ha : IsAlternating a) :
    IsSkewSymmetric a := by
  intro i j hij v
  have hz : a (update (update v i (v i + v j)) j (v i + v j)) = 0 :=
    ha _ i j (by rw [update_of_ne hij, update_self, update_self]) hij
  have hzi : a (update (update v j (v i)) i (v i)) = 0 :=
    ha _ i j (by rw [update_self, update_of_ne hij.symm, update_self]) hij
  have hzj : a (update (update v j (v j)) i (v j)) = 0 :=
    ha _ i j (by rw [update_self, update_of_ne hij.symm, update_self]) hij
  rw [a.map_update_add,
    update_commute v i j hij (v i + v j) (v i),
    update_commute v i j hij (v i + v j) (v j),
    a.map_update_add, a.map_update_add, hzi, hzj, zero_add, add_zero,
    update_same, update_same] at hz
  have hs : update (update v j (v i)) i (v j) = v ∘ Permutations.swap i j := by
    rw [comp_swap_eq_update v i j hij, update_commute v i j hij]
  rw [hs] at hz
  exact eq_neg_of_add_eq_zero_left hz

/-- The actual signed factorial average of native multilinear maps. -/
def alternatize {n : ℕ} (a : MultilinearMap R (fun _ : Fin n => V) W) : MultilinearMap R (fun _ : Fin n => V) W :=
  (n.factorial : R)⁻¹ • ((Permutations.finPermList n).map fun σ =>
    PermutationSign.sign (R := R) σ • Symmetrization.reindex σ a).sum

@[simp] theorem alternatize_apply {n : ℕ} (a : MultilinearMap R (fun _ : Fin n => V) W) (v : Fin n → V) :
    alternatize a v = (n.factorial : R)⁻¹ •
      ((Permutations.finPermList n).map fun (σ : Equiv.Perm (Fin n)) =>
        PermutationSign.sign (R := R) σ • a (v ∘ σ)).sum := by
  change (n.factorial : R)⁻¹ •
    (((Permutations.finPermList n).map fun σ =>
      PermutationSign.sign (R := R) σ • Symmetrization.reindex σ a).sum v) = _
  rw [Symmetrization.list_sum_apply, List.map_map]
  rfl

/-- Reordering the arguments multiplies the actual average by the proved sign. -/
theorem alternatize_perm {n : ℕ} (a : MultilinearMap R (fun _ : Fin n => V) W)
    (τ : Equiv.Perm (Fin n)) (v : Fin n → V) :
    alternatize a (v ∘ τ) = PermutationSign.sign (R := R) τ • alternatize a v := by
  let f : Equiv.Perm (Fin n) → W := fun σ => PermutationSign.sign (R := R) σ • a (v ∘ σ)
  have ht (σ : Equiv.Perm (Fin n)) :
      PermutationSign.sign (R := R) σ • a ((v ∘ τ) ∘ σ) =
        PermutationSign.sign (R := R) τ • f (Symmetrization.leftMultiply τ σ) := by
    change PermutationSign.sign (R := R) σ • a ((v ∘ τ) ∘ σ) =
      PermutationSign.sign (R := R) τ •
        (PermutationSign.sign (R := R) (τ * σ) • a ((v ∘ τ) ∘ σ))
    rw [PermutationSign.sign_mul, ← mul_smul, ← mul_assoc, PermutationSign.sign_square, one_mul]
  have hm : (Permutations.finPermList n).map
      (fun σ => PermutationSign.sign (R := R) σ • a ((v ∘ τ) ∘ σ)) =
      (Permutations.finPermList n).map
        (fun σ => PermutationSign.sign (R := R) τ • f (Symmetrization.leftMultiply τ σ)) := by
    apply List.map_congr_left
    intro σ _
    exact ht σ
  have hs : ((Permutations.finPermList n).map
      (fun σ => PermutationSign.sign (R := R) σ • a ((v ∘ τ) ∘ σ))).sum =
      PermutationSign.sign (R := R) τ • ((Permutations.finPermList n).map f).sum := by
    rw [hm, Symmetrization.list_sum_smul,
      Symmetrization.sum_reindex (Permutations.finPermList n)
        (Permutations.nodup_finPermList n) (Permutations.mem_finPermList n)
        (Symmetrization.leftMultiply τ) f]
  rw [alternatize_apply, alternatize_apply, hs]
  exact smul_comm _ _ _

theorem alternatize_isSkewSymmetric {n : ℕ} (a : MultilinearMap R (fun _ : Fin n => V) W) :
    IsSkewSymmetric (alternatize a) := by
  intro i j hij v
  rw [alternatize_perm, PermutationSign.sign_swap i j hij, neg_smul, one_smul]

/-- Transposition induction gives the full sign rule for a skew-symmetric map. -/
theorem map_perm_of_isSkewSymmetric {n : ℕ} (a : MultilinearMap R (fun _ : Fin n => V) W)
    (ha : IsSkewSymmetric a) (σ : Equiv.Perm (Fin n)) (v : Fin n → V) :
    a (v ∘ σ) = PermutationSign.sign (R := R) σ • a v := by
  apply Symmetrization.permutation_induction
    (fun τ => ∀ v, a (v ∘ τ) = PermutationSign.sign (R := R) τ • a v) ?_ ?_
    (Permutations.mem_finPermList n σ) v
  · intro w
    rw [PermutationSign.sign_one, one_smul]
    rfl
  · intro i j τ hτ w
    by_cases hij : i = j
    · subst j
      rw [Symmetrization.swap_self]
      exact hτ w
    · change a ((w ∘ Permutations.swap i j) ∘ τ) =
        PermutationSign.sign (R := R) (Permutations.swap i j * τ) • a w
      rw [hτ, ha i j hij w, PermutationSign.sign_mul,
        PermutationSign.sign_swap i j hij, neg_one_mul, smul_neg, neg_smul]

theorem map_perm_of_isAlternating {n : ℕ} (a : MultilinearMap R (fun _ : Fin n => V) W)
    (ha : IsAlternating a) (σ : Equiv.Perm (Fin n)) (v : Fin n → V) :
    a (v ∘ σ) = PermutationSign.sign (R := R) σ • a v :=
  map_perm_of_isSkewSymmetric a (skew_of_alternating a ha) σ v

theorem alternatize_add {n : ℕ} (a b : MultilinearMap R (fun _ : Fin n => V) W) :
    alternatize (a + b) = alternatize a + alternatize b := by
  apply MultilinearMap.ext
  intro v
  simp only [alternatize_apply, add_apply, smul_add, Symmetrization.list_sum_add]

theorem alternatize_smul {n : ℕ} (r : R) (a : MultilinearMap R (fun _ : Fin n => V) W) :
    alternatize (r • a) = r • alternatize a := by
  apply MultilinearMap.ext
  intro v
  simp only [alternatize_apply, smul_apply]
  have hm : (Permutations.finPermList n).map
      (fun σ => PermutationSign.sign (R := R) σ • (r • a (v ∘ σ))) =
      (Permutations.finPermList n).map
        (fun σ => r • (PermutationSign.sign (R := R) σ • a (v ∘ σ))) := by
    apply List.map_congr_left
    intro σ _
    exact smul_comm _ _ _
  rw [hm, Symmetrization.list_sum_smul]
  exact smul_comm _ _ _

/-- Alternation is a native linear endomorphism. -/
def operator (n : ℕ) : (MultilinearMap R (fun _ : Fin n => V) W) →ₗ[R] (MultilinearMap R (fun _ : Fin n => V) W) where
  toFun := alternatize
  map_add' := alternatize_add
  map_smul' := alternatize_smul

/-- The native submodule specified by diagonal vanishing. -/
def alternatingSubmodule (n : ℕ) : Submodule R (MultilinearMap R (fun _ : Fin n => V) W) where
  carrier := {a | IsAlternating (R := R) (V := V) (W := W) (n := n) a}
  zero_mem' := by intro v i j _ _; rfl
  add_mem' := by
    intro a b ha hb v i j h hij
    change a v + b v = 0
    rw [ha v i j h hij, hb v i j h hij, add_zero]
  smul_mem' := by
    intro c a ha v i j h hij
    change c • a v = 0
    rw [ha v i j h hij, smul_zero]

@[simp] theorem mem_alternatingSubmodule {n : ℕ} (a : MultilinearMap R (fun _ : Fin n => V) W) :
    a ∈ alternatingSubmodule (R := R) (V := V) (W := W) n ↔ IsAlternating a := Iff.rfl

/-- Linear pullback commutes with the constructed signed average. -/
theorem pullback_alternatize {n : ℕ} (a : MultilinearMap R (fun _ : Fin n => V) W) (F : U →ₗ[R] V) :
    Symmetrization.pullback (alternatize a) F =
      alternatize (Symmetrization.pullback a F) := by
  apply MultilinearMap.ext
  intro v
  simp only [Symmetrization.pullback_apply, alternatize_apply, Function.comp_def]

theorem pullback_isAlternating {n : ℕ} (a : MultilinearMap R (fun _ : Fin n => V) W)
    (ha : IsAlternating a) (F : U →ₗ[R] V) :
    IsAlternating (Symmetrization.pullback a F) := by
  intro v i j h hij
  exact ha (fun k => F (v k)) i j (congrArg F h) hij

variable [CharZero R]

/-- Over a characteristic-zero field, skew symmetry implies diagonal vanishing. -/
theorem alternating_of_skew {n : ℕ} (a : MultilinearMap R (fun _ : Fin n => V) W)
    (ha : IsSkewSymmetric a) : IsAlternating a := by
  intro v i j he hij
  have hv : v ∘ Permutations.swap i j = v := by
    funext k
    by_cases hi : k = i
    · subst k
      simpa only [Function.comp_apply, Permutations.swap_apply_left] using he.symm
    · by_cases hj : k = j
      · subst k
        simpa only [Function.comp_apply, Permutations.swap_apply_right] using he
      · simp only [Function.comp_apply, Permutations.swap_apply_of_ne_of_ne hi hj]
  have hs := ha i j hij v
  rw [hv] at hs
  have hz : a v + a v = 0 := by
    calc
      a v + a v = a v + (-a v) := congrArg (fun w => a v + w) hs
      _ = 0 := add_neg_cancel _
  have hh := Involution.half_double (R := R) (a v)
  rw [hz, smul_zero] at hh
  exact hh.symm

theorem isAlternating_iff_skew {n : ℕ} (a : MultilinearMap R (fun _ : Fin n => V) W) :
    IsAlternating a ↔ IsSkewSymmetric a :=
  ⟨skew_of_alternating a, alternating_of_skew a⟩

/-- The actual signed average is alternating in every finite degree. -/
theorem alternatize_isAlternating {n : ℕ} (a : MultilinearMap R (fun _ : Fin n => V) W) :
    IsAlternating (alternatize a) :=
  alternating_of_skew _ (alternatize_isSkewSymmetric a)

/-- Alternating maps are fixed by the signed factorial average. -/
theorem alternatize_of_isAlternating {n : ℕ} (a : MultilinearMap R (fun _ : Fin n => V) W)
    (ha : IsAlternating a) : alternatize a = a := by
  apply MultilinearMap.ext
  intro v
  rw [alternatize_apply]
  have hm : (Permutations.finPermList n).map
      (fun σ => PermutationSign.sign (R := R) σ • a (v ∘ σ)) =
      (Permutations.finPermList n).map (fun _ => a v) := by
    apply List.map_congr_left
    intro σ _
    rw [map_perm_of_isAlternating a ha σ v, ← mul_smul,
      PermutationSign.sign_square, one_smul]
  rw [hm, Symmetrization.list_sum_const, Permutations.length_finPermList,
    Symmetrization.factorial_cancel]

theorem alternatize_eq_self_iff {n : ℕ} (a : MultilinearMap R (fun _ : Fin n => V) W) :
    alternatize a = a ↔ IsAlternating a := by
  constructor
  · intro h
    exact h ▸ alternatize_isAlternating a
  · exact alternatize_of_isAlternating a

theorem alternatize_idempotent {n : ℕ} (a : MultilinearMap R (fun _ : Fin n => V) W) :
    alternatize (alternatize a) = alternatize a :=
  alternatize_of_isAlternating _ (alternatize_isAlternating a)

/-- Alternation with its native alternating-map codomain. -/
def toAlternating {n : ℕ} (a : MultilinearMap R (fun _ : Fin n => V) W) : V [⋀^Fin n]→ₗ[R] W :=
  nativeOfAlternating (alternatize a) (alternatize_isAlternating a)

@[simp] theorem toAlternating_apply {n : ℕ} (a : MultilinearMap R (fun _ : Fin n => V) W) (v : Fin n → V) :
    toAlternating a v = alternatize a v := rfl

/-- An actual linear map into the native space of alternating maps. -/
def toAlternatingLinear (n : ℕ) : (MultilinearMap R (fun _ : Fin n => V) W) →ₗ[R] (V [⋀^Fin n]→ₗ[R] W) where
  toFun := toAlternating
  map_add' a b := by
    apply AlternatingMap.ext
    intro v
    exact congrArg (fun c : MultilinearMap R (fun _ : Fin n => V) W => c v) (alternatize_add a b)
  map_smul' c a := by
    apply AlternatingMap.ext
    intro v
    exact congrArg (fun b : MultilinearMap R (fun _ : Fin n => V) W => b v) (alternatize_smul c a)

/-- The constructed map is a retraction of the native alternating-map inclusion. -/
theorem toAlternating_retract {n : ℕ} (a : V [⋀^Fin n]→ₗ[R] W) :
    toAlternating a.toMultilinearMap = a := by
  apply AlternatingMap.ext
  intro v
  change alternatize a.toMultilinearMap v = a v
  rw [alternatize_of_isAlternating a.toMultilinearMap a.map_eq_zero_of_eq']
  rfl

/-- The same averaging operation as a retraction onto the native submodule. -/
def toAlternatingSubmodule (n : ℕ) : (MultilinearMap R (fun _ : Fin n => V) W) →ₗ[R]
    alternatingSubmodule (R := R) (V := V) (W := W) n where
  toFun a := ⟨alternatize a, alternatize_isAlternating a⟩
  map_add' a b := Subtype.ext (alternatize_add a b)
  map_smul' c a := Subtype.ext (alternatize_smul c a)

theorem toAlternatingSubmodule_retract {n : ℕ}
    (a : alternatingSubmodule (R := R) (V := V) (W := W) n) :
    toAlternatingSubmodule n (a : MultilinearMap R (fun _ : Fin n => V) W) = a :=
  Subtype.ext (alternatize_of_isAlternating (a : MultilinearMap R (fun _ : Fin n => V) W) a.property)

theorem alternatize_degree_zero (a : MultilinearMap R (fun _ : Fin 0 => V) W) : alternatize a = a := by
  apply alternatize_of_isAlternating
  intro v i
  exact Fin.elim0 i

theorem alternatize_degree_one (a : MultilinearMap R (fun _ : Fin 1 => V) W) : alternatize a = a := by
  apply alternatize_of_isAlternating
  intro v i j _ hij
  exact False.elim (hij ((Fin.eq_zero i).trans (Fin.eq_zero j).symm))

end Lee.ChoiceFree.Alternation
end -- Close the original anonymous public section.
end LeeChoiceFreePart30

/-! Part 31: Lee.Constructive.CountableImageBoundary
Source SHA256: b43727f194e1f7dffa922370c175266291b4d95ba05cae41ca6927028907db66
-/
section LeeChoiceFreePart31






/-!
# Searchable countable images without selection

A supplied decoder and decisions in the image permit an actual least-code
search. This proves native injection-based countability of the range, without
selecting representatives from propositional surjectivity. Decidable equality
is input data, not a classical instance installed by this module.
-/

@[expose] public section
set_option autoImplicit false
namespace Lee.Constructive.CountableImage

universe u v w

variable {A : Type u} {B : Type v} {C : Type w}

/-- Unbounded search supplies simultaneous witnesses in a natural-number
codomain for an arbitrary parameter type. The predicate decisions are actual
data; no countable selection principle is needed. -/
def natSearchWitnesses (R : A → Nat → Prop)
    (dec : ∀ a n, Decidable (R a n)) (h : ∀ a, ∃ n, R a n) :
    (a : A) → {n : Nat // R a n} := fun a =>
  letI : DecidablePred (R a) := dec a
  ⟨Nat.find (h a), Nat.find_spec (h a)⟩

theorem natSearchWitnesses_spec (R : A → Nat → Prop)
    (dec : ∀ a n, Decidable (R a n)) (h : ∀ a, ∃ n, R a n) (a : A) :
    R a (natSearchWitnesses R dec h a).val :=
  (natSearchWitnesses R dec h a).property

theorem exists_nat_witnesses_of_decidable (R : A → Nat → Prop)
    (dec : ∀ a n, Decidable (R a n)) (h : ∀ a, ∃ n, R a n) :
    ∃ f : A → Nat, ∀ a, R a (f a) :=
  ⟨fun a => (natSearchWitnesses R dec h a).val,
    natSearchWitnesses_spec R dec h⟩

/-- Actual least preimage in a natural-number enumeration. Equality tests are
explicit data, and the existence proof only certifies termination. -/
def natPreimage (f : Nat → B) (dec : ∀ n b, Decidable (f n = b))
    (b : B) (hb : ∃ n, f n = b) : {n : Nat // f n = b} :=
  letI : DecidablePred (fun n => f n = b) := fun n => dec n b
  ⟨Nat.find hb, Nat.find_spec hb⟩

theorem natPreimage_spec (f : Nat → B) (dec : ∀ n b, Decidable (f n = b))
    (b : B) (hb : ∃ n, f n = b) : f (natPreimage f dec b hb).val = b :=
  (natPreimage f dec b hb).property

theorem natPreimage_le (f : Nat → B) (dec : ∀ n b, Decidable (f n = b))
    (b : B) (hb : ∃ n, f n = b) {n : Nat} (hn : f n = b) :
    (natPreimage f dec b hb).val ≤ n := by
  let : DecidablePred (fun n => f n = b) := fun n => dec n b
  exact Nat.find_min' hb hn

/-- The least-code embedding of a range, with all comparisons supplied. -/
def natRangeEmbedding (f : Nat → B) (dec : ∀ n b, Decidable (f n = b)) :
    Set.range f ↪ Nat where
  toFun b := (natPreimage f dec b.val b.property).val
  inj' a b h := by
    apply Subtype.ext
    exact (natPreimage_spec f dec a.val a.property).symm.trans
      ((congrArg f h).trans (natPreimage_spec f dec b.val b.property))

theorem countable_nat_range (f : Nat → B) (dec : ∀ n b, Decidable (f n = b)) :
    (Set.range f).Countable :=
  ⟨⟨natRangeEmbedding f dec, (natRangeEmbedding f dec).injective⟩⟩

/-- A supplied equality decision gives the comparison data needed above. -/
theorem countable_nat_range_of_decidableEq [DecidableEq B] (f : Nat → B) :
    (Set.range f).Countable :=
  countable_nat_range f (fun _ _ => inferInstance)

/-- An actual section of a surjective natural-number enumeration, constructed
by search rather than a choice principle. -/
def natSection [DecidableEq B] (f : Nat → B) (hf : Function.Surjective f) : B → Nat :=
  fun b => (natPreimage f (fun _ _ => inferInstance) b (hf b)).val

theorem natSection_rightInverse [DecidableEq B] (f : Nat → B)
    (hf : Function.Surjective f) : Function.RightInverse (natSection f hf) f :=
  fun b => natPreimage_spec f (fun _ _ => inferInstance) b (hf b)

theorem natSection_injective [DecidableEq B] (f : Nat → B)
    (hf : Function.Surjective f) : Function.Injective (natSection f hf) := by
  intro a b h
  exact (natSection_rightInverse f hf a).symm.trans
    ((congrArg f h).trans (natSection_rightInverse f hf b))

theorem countable_of_surjective_nat [DecidableEq B] (f : Nat → B)
    (hf : Function.Surjective f) : Countable B :=
  ⟨⟨natSection f hf, natSection_injective f hf⟩⟩

/-- Searching an actual `Encodable` decoder needs no equality decision on its
source type; only the decoded image is compared. -/
def imageCode [Encodable A] [DecidableEq B] (f : A → B) (b : Set.range f) : Nat :=
  Nat.find (show ∃ n, (Encodable.decode (α := A) n).map f = some b.val from by
    obtain ⟨a, ha⟩ := b.property
    refine ⟨Encodable.encode a, ?_⟩
    rw [Encodable.encodek]
    exact congrArg some ha)

theorem imageCode_spec [Encodable A] [DecidableEq B] (f : A → B)
    (b : Set.range f) : (Encodable.decode (α := A) (imageCode f b)).map f = some b.val := by
  unfold imageCode
  exact Nat.find_spec (p := fun n => (Encodable.decode (α := A) n).map f = some b.val) _

theorem imageCode_le_encode [Encodable A] [DecidableEq B] (f : A → B) (a : A) :
    imageCode f ⟨f a, ⟨a, rfl⟩⟩ ≤ Encodable.encode a := by
  apply Nat.find_min'
  rw [Encodable.encodek]
  rfl

/-- Native injection data for the range of a map on an encoded source. -/
def rangeEmbedding [Encodable A] [DecidableEq B] (f : A → B) : Set.range f ↪ Nat where
  toFun := imageCode f
  inj' a b h := by
    apply Subtype.ext
    apply Option.some.inj
    exact (imageCode_spec f a).symm.trans
      ((congrArg (fun n => (Encodable.decode (α := A) n).map f) h).trans (imageCode_spec f b))

theorem countable_range [Encodable A] [DecidableEq B] (f : A → B) :
    (Set.range f).Countable :=
  ⟨⟨rangeEmbedding f, (rangeEmbedding f).injective⟩⟩

/-- A surjective map on an actual encoded source has a countable target when
its equality is decidable; no general Countable-to-Encodable selection is used. -/
theorem countable_of_surjective [Encodable A] [DecidableEq B] (f : A → B)
    (hf : Function.Surjective f) : Countable B := by
  let embed : B ↪ Nat :=
    { toFun := fun b => imageCode f ⟨b, hf b⟩
      inj' := fun a b h => congrArg Subtype.val ((rangeEmbedding f).injective h) }
  exact ⟨⟨embed, embed.injective⟩⟩

/-- Decoding the least successful image code gives actual preimages for a
surjection on an encoded source. -/
def encodedPreimage [Encodable A] [DecidableEq B] (f : A → B)
    (b : B) (hb : ∃ a, f a = b) : {a : A // f a = b} :=
  let n := imageCode f ⟨b, hb⟩
  have hn : (Encodable.decode (α := A) n).map f = some b := imageCode_spec f ⟨b, hb⟩
  match he : Encodable.decode (α := A) n with
  | none => False.elim (by rw [he] at hn; cases hn)
  | some a => ⟨a, by rw [he] at hn; exact Option.some.inj hn⟩

theorem encodedPreimage_spec [Encodable A] [DecidableEq B] (f : A → B)
    (b : B) (hb : ∃ a, f a = b) : f (encodedPreimage f b hb).val = b :=
  (encodedPreimage f b hb).property

/-- An actual section, for any actual decoder and decidable image equality. -/
def encodedSection [Encodable A] [DecidableEq B] (f : A → B)
    (hf : Function.Surjective f) : B → A :=
  fun b => (encodedPreimage f b (hf b)).val

theorem encodedSection_rightInverse [Encodable A] [DecidableEq B] (f : A → B)
    (hf : Function.Surjective f) : Function.RightInverse (encodedSection f hf) f :=
  fun b => encodedPreimage_spec f b (hf b)

/-- A bijection on a searchable source has an actual native inverse with the
stated image-equality data. -/
def encodedEquivOfBijective [Encodable A] [DecidableEq B] (f : A → B)
    (hf : Function.Bijective f) : A ≃ B where
  toFun := f
  invFun := encodedSection f hf.2
  left_inv a := hf.1 (encodedSection_rightInverse f hf.2 (f a))
  right_inv := encodedSection_rightInverse f hf.2

@[simp] theorem encodedEquivOfBijective_apply [Encodable A] [DecidableEq B]
    (f : A → B) (hf : Function.Bijective f) (a : A) :
    encodedEquivOfBijective f hf a = f a := rfl

@[simp] theorem encodedEquivOfBijective_symm_apply [Encodable A] [DecidableEq B]
    (f : A → B) (hf : Function.Bijective f) (b : B) :
    (encodedEquivOfBijective f hf).symm b = encodedSection f hf.2 b := rfl

/-- Set-image countability from an actual encoding of the source subset. -/
theorem countable_image [DecidableEq B] (s : Set A) [Encodable s] (f : A → B) :
    (f '' s).Countable := by
  let g : s → B := fun a => f a.val
  have he : f '' s = Set.range g := by
    apply Set.ext
    intro b
    constructor
    · rintro ⟨a, ha, hab⟩
      exact ⟨⟨a, ha⟩, hab⟩
    · rintro ⟨a, hab⟩
      exact ⟨a.val, a.property, hab⟩
  rw [he]
  exact countable_range g

end Lee.Constructive.CountableImage
end -- Close the original anonymous public section.
end LeeChoiceFreePart31

/-! Part 32: Lee.Topology.ChoiceFreeBasisClosure
Source SHA256: 59ed4a0a6b533ae29ffb0e789c14bef24bc072f154aaf87378d3c7e2156e521a
-/
section LeeChoiceFreePart32






/-!
# Bases under initial topologies, open images, and countable products

All families below are actual indexed bases. Pulling back a basis, restricting
it to any subspace, and taking its image under a supplied continuous open
surjection preserve the index type; they do not choose representatives.

For products, finite lists of coordinate/basis-index pairs give an indexed
basis. Native injective countability of the coordinate type suffices for the
existence of an enumerated product basis: code-fibre unions remove the former
need for a supplied decoding operation. The family of factor bases remains
actual input; it is not selected from pointwise existence here.
-/

@[expose] public section

namespace Lee.Topology.ChoiceFree

open Set

universe u v w z

variable {X : Type u} {Y : Type v} {I : Type w} {J : Type z}
variable [tX : TopologicalSpace X] [tY : TopologicalSpace Y]

local instance instBasisSubspace (S : Set X) : TopologicalSpace S := subspaceTopology S

namespace IndexedBasis

/-- The basis preimages form an actual basis for the initial topology. -/
def induced (B : IndexedBasis I Y) (f : X → Y) :
    @IndexedBasis I X (inducedTopology f tY) := by
  letI : TopologicalSpace X := inducedTopology f tY
  exact {
    sets := fun i => f ⁻¹' B.sets i
    isOpen := fun i => ⟨B.sets i, B.isOpen i, rfl⟩
    exists_subset := by
      intro U hU x hx
      obtain ⟨V, hV, rfl⟩ := hU
      obtain ⟨i, hi, hiV⟩ := B.exists_subset V hV (f x) hx
      exact ⟨i, hi, fun _ hy => hiV hy⟩ }

omit tX in
@[simp] theorem induced_sets (B : IndexedBasis I Y) (f : X → Y) (i : I) :
    @IndexedBasis.sets I X (inducedTopology f tY) (B.induced f) i = f ⁻¹' B.sets i := rfl

/-- Every subspace inherits a basis with exactly the original index. -/
def subspace (B : IndexedBasis I X) (S : Set X) :
    @IndexedBasis I S (subspaceTopology S) := B.induced Subtype.val

@[simp] theorem subspace_sets (B : IndexedBasis I X) (S : Set X) (i : I) :
    (B.subspace S).sets i = Subtype.val ⁻¹' B.sets i := rfl

/-- Images of an actual basis under a continuous open surjection form an
actual basis. No section or representative of a fibre is selected. -/
def openImage (B : IndexedBasis I X) (f : X → Y)
    (hc : Continuous f) (ho : IsOpenMap f) (hs : Function.Surjective f) :
    IndexedBasis I Y where
  sets i := f '' B.sets i
  isOpen i := ho _ (B.isOpen i)
  exists_subset U hU y hy := by
    obtain ⟨x, rfl⟩ := hs y
    obtain ⟨i, hi, hiU⟩ := B.exists_subset (f ⁻¹' U) (hc.isOpen_preimage U hU) x hy
    refine ⟨i, ⟨x, hi, rfl⟩, ?_⟩
    rintro _ ⟨a, ha, rfl⟩
    exact hiU ha

@[simp] theorem openImage_sets (B : IndexedBasis I X) (f : X → Y)
    (hc : Continuous f) (ho : IsOpenMap f) (hs : Function.Surjective f) (i : I) :
    (B.openImage f hc ho hs).sets i = f '' B.sets i := rfl

/-- A supplied homeomorphism transports the basis by actual images. -/
def homeomorph (B : IndexedBasis I X) (e : X ≃ₜ Y) : IndexedBasis I Y :=
  B.openImage e e.continuous
    (fun U hU => by
      have heq : e '' U = e.symm ⁻¹' U := by
        apply Set.ext
        intro y
        constructor
        · rintro ⟨x, hx, rfl⟩
          change e.symm (e x) ∈ U
          rw [e.symm_apply_apply]
          exact hx
        · intro hy
          exact ⟨e.symm y, hy, e.apply_symm_apply y⟩
      exact heq.symm ▸ e.symm.continuous.isOpen_preimage U hU)
    (fun y => ⟨e.symm y, e.apply_symm_apply y⟩)

/-- A codomain basis suffices for the open-preimage test for continuity. -/
theorem continuous_iff_preimages (B : IndexedBasis I Y) (f : X → Y) :
    Continuous f ↔ ∀ i, IsOpen (f ⁻¹' B.sets i) := by
  constructor
  · intro hf i
    exact hf.isOpen_preimage _ (B.isOpen i)
  · intro hf
    refine ⟨?_⟩
    intro U hU
    apply isOpen_of_open_neighborhoods
    intro x hx
    obtain ⟨i, hi, hiU⟩ := B.exists_subset U hU (f x) hx
    exact ⟨f ⁻¹' B.sets i, hf i, hi, fun _ hy => hiU hy⟩

/-- Continuity can be tested using only local refinements between two actual
bases. No family of refining indices is selected. -/
theorem continuous_iff_local (B : IndexedBasis I X) (C : IndexedBasis J Y)
    (f : X → Y) :
    Continuous f ↔ ∀ x j, f x ∈ C.sets j →
      ∃ i, x ∈ B.sets i ∧ B.sets i ⊆ f ⁻¹' C.sets j := by
  rw [C.continuous_iff_preimages f]
  constructor
  · intro hf x j hx
    exact B.exists_subset _ (hf j) x hx
  · intro hf j
    exact (B.isOpen_iff _).2 (fun x hx => hf x j hx)

/-- The native interior is the union of all basis sets contained in the set.
This direction needs no classical complement argument. -/
theorem mem_interior_iff (B : IndexedBasis I X) (S : Set X) (x : X) :
    x ∈ interior S ↔ ∃ i, x ∈ B.sets i ∧ B.sets i ⊆ S := by
  constructor
  · rintro ⟨U, ⟨hU, hUS⟩, hx⟩
    obtain ⟨i, hi, hiU⟩ := B.exists_subset U hU x hx
    exact ⟨i, hi, fun _ hy => hUS (hiU hy)⟩
  · rintro ⟨i, hi, hiS⟩
    exact ⟨B.sets i, ⟨B.isOpen i, hiS⟩, hi⟩

theorem interior_eq_union (B : IndexedBasis I X) (S : Set X) :
    interior S = {x | ∃ i, B.sets i ⊆ S ∧ x ∈ B.sets i} := by
  apply Set.ext
  intro x
  rw [B.mem_interior_iff S x]
  exact ⟨fun ⟨i, hi, hiS⟩ => ⟨i, hiS, hi⟩,
    fun ⟨i, hiS, hi⟩ => ⟨i, hi, hiS⟩⟩

omit tX in
/-- Countable indexed bases are preserved by initial topologies. -/
theorem hasCountableOpenBasis_induced [Countable I] (B : IndexedBasis I Y)
    (f : X → Y) : @HasCountableOpenBasis.{u,w} X (inducedTopology f tY) :=
  ⟨I, B.induced f, inferInstance⟩

/-- Countable indexed bases are hereditary to arbitrary subspaces. -/
theorem hasCountableOpenBasis_subspace [Countable I] (B : IndexedBasis I X)
    (S : Set X) : @HasCountableOpenBasis.{u,w} S (subspaceTopology S) :=
  ⟨I, B.subspace S, inferInstance⟩

/-- Continuous open surjections preserve existence of a countable indexed
basis without selecting a section. -/
theorem hasCountableOpenBasis_openImage [Countable I] (B : IndexedBasis I X)
    (f : X → Y) (hc : Continuous f) (ho : IsOpenMap f)
    (hs : Function.Surjective f) : HasCountableOpenBasis.{v,w} Y :=
  ⟨I, B.openImage f hc ho hs, inferInstance⟩

end IndexedBasis

namespace EnumeratedBasis

/-- Actual enumerated bases restrict directly to arbitrary subspaces. -/
def subspace (B : EnumeratedBasis X) (S : Set X) :
    @EnumeratedBasis S (subspaceTopology S) where
  sets := (B.toIndexedBasis.subspace S).sets
  isOpen := (B.toIndexedBasis.subspace S).isOpen
  exists_subset := (B.toIndexedBasis.subspace S).exists_subset

/-- Actual enumerated bases pass directly to continuous open images. -/
def openImage (B : EnumeratedBasis X) (f : X → Y)
    (hc : Continuous f) (ho : IsOpenMap f) (hs : Function.Surjective f) :
    EnumeratedBasis Y where
  sets := (B.toIndexedBasis.openImage f hc ho hs).sets
  isOpen := (B.toIndexedBasis.openImage f hc ho hs).isOpen
  exists_subset := (B.toIndexedBasis.openImage f hc ho hs).exists_subset

end EnumeratedBasis

/-- Native second countability yields an enumerated basis on every subspace,
with the explicit choice-free subspace topology. -/
theorem nonempty_enumeratedBasis_subspace_of_secondCountable
    [SecondCountableTopology X] (S : Set X) :
    Nonempty (@EnumeratedBasis S (subspaceTopology S)) := by
  obtain ⟨B⟩ := nonempty_enumeratedBasis_of_secondCountable (X := X)
  exact ⟨B.subspace S⟩

/-- A continuous open surjection out of a native second-countable space yields
existence of an enumerated target basis; no native image-countability theorem
or section is used. -/
theorem nonempty_enumeratedBasis_openImage_of_secondCountable
    [SecondCountableTopology X] (f : X → Y) (hc : Continuous f)
    (ho : IsOpenMap f) (hs : Function.Surjective f) :
    Nonempty (EnumeratedBasis Y) := by
  obtain ⟨B⟩ := nonempty_enumeratedBasis_of_secondCountable (X := X)
  exact ⟨B.openImage f hc ho hs⟩

section Products

variable {ι : Type u} {Z : ι → Type v} [tZ : ∀ i, TopologicalSpace (Z i)]

local instance instBasisPi : TopologicalSpace (∀ i, Z i) := piTopology tZ

/-- Finite lists of coordinate/basis-index pairs form an actual indexed basis
for an arbitrary dependent product. No index encoding is needed. -/
def piIndexedBasis (B : ∀ i, EnumeratedBasis (Z i)) :
    @IndexedBasis (List (ι × Nat)) (∀ i, Z i) (piTopology tZ) where
  sets := basisCylinder B
  isOpen := isOpen_basisCylinder B
  exists_subset U hU x hx := by
    obtain ⟨l, hxl, hl⟩ := hU x hx
    obtain ⟨m, hxm, hm⟩ := exists_basisCylinder_subset B l x hxl
    exact ⟨m, hxm, fun _ hy => hl (hm hy)⟩

/-- An injected coordinate index gives an actual enumerated product basis by
code-fibre unions; a decoder is unnecessary. -/
def piEnumeratedBasisOfEmbedding (e : ι ↪ Nat)
    (B : ∀ i, EnumeratedBasis (Z i)) :
    @EnumeratedBasis (∀ i, Z i) (piTopology tZ) :=
  (piIndexedBasis B).enumeratedOfEmbedding
    (Lee.Constructive.CountableCoding.listEmbedding
      (Lee.Constructive.CountableCoding.productEmbedding e (Function.Embedding.refl Nat)))

/-- Native injective countability of the coordinate type suffices, provided
actual factor bases are supplied. There is no `Encodable` hypothesis. -/
theorem nonempty_piEnumeratedBasis_of_countable [Countable ι]
    (B : ∀ i, EnumeratedBasis (Z i)) :
    Nonempty (@EnumeratedBasis (∀ i, Z i) (piTopology tZ)) := by
  obtain ⟨e, he⟩ := Countable.exists_injective_nat ι
  exact ⟨piEnumeratedBasisOfEmbedding ⟨e, he⟩ B⟩

/-- The corresponding indexed countable basis statement preserves the supplied
family of factor bases and needs no inverse selection. -/
theorem hasCountableOpenBasis_pi_of_countable [Countable ι]
    (B : ∀ i, EnumeratedBasis (Z i)) :
    @HasCountableOpenBasis.{max u v,0} (∀ i, Z i) (piTopology tZ) := by
  obtain ⟨C⟩ := nonempty_piEnumeratedBasis_of_countable B
  exact hasCountableOpenBasis_of_enumerated C

end Products

end Lee.Topology.ChoiceFree
end -- Close the original anonymous public section.
end LeeChoiceFreePart32

/-! Part 33: Lee.Topology.ChoiceFreeLocalBasis
Source SHA256: b8ecc1db7a3a034945ea39b3f233ba4de910fad20aa9904ba4f51bd7a0a966bf
-/
section LeeChoiceFreePart33





/-!
# Decreasing local bases and the exact sequence-selection step

A supplied enumerated basis gives a canonical decreasing sequence of sets at a
point. Its n-th constraint is the implication `x ∈ B n → y ∈ B n`, so the sets
are defined without a decidability instance or any selection. Their openness
is proved under explicitly supplied excluded middle, not `Classical.choice`.
No Countable Choice is needed to construct the decreasing local basis.

Sequence convergence is stated by open neighbourhoods. Actual points in the
successive neighborhoods suffice unconditionally for the convergence proof.
For a closure point, selecting one point of the given set in every successive
neighborhood is isolated in a theorem with the explicit `NatChoice` premise.
No native filter, first-countability, or sequential-space instance is asserted.
-/

@[expose] public section

namespace Lee.Topology.ChoiceFree

open Set
open Lee.Constructive.CountableChoiceBoundary

universe u v w

variable {X : Type u} {Y : Type v} {I : Type w}
variable [TopologicalSpace X] [TopologicalSpace Y]

/-- Convergence expressed solely by eventual membership in every open
neighbourhood. No filter implementation is imported into this definition. -/
def ConvergesByOpens (s : Nat → X) (x : X) : Prop :=
  ∀ U : Set X, IsOpen U → x ∈ U → ∃ N, ∀ n, N ≤ n → s n ∈ U

/-- Meeting all open neighbourhoods, in the positive existential formulation. -/
def AdherentByOpens (S : Set X) (x : X) : Prop :=
  ∀ U : Set X, IsOpen U → x ∈ U → ∃ y, y ∈ S ∧ y ∈ U

namespace IndexedBasis

/-- Basis neighbourhoods suffice for the positive adherence condition. -/
theorem adherentByOpens_iff (B : IndexedBasis I X) (S : Set X) (x : X) :
    AdherentByOpens S x ↔ ∀ i, x ∈ B.sets i → ∃ y, y ∈ S ∧ y ∈ B.sets i := by
  constructor
  · intro h i hi
    exact h _ (B.isOpen i) hi
  · intro h U hU hx
    obtain ⟨i, hi, hiU⟩ := B.exists_subset U hU x hx
    obtain ⟨y, hyS, hyi⟩ := h i hi
    exact ⟨y, hyS, hiU hyi⟩

/-- Basis neighbourhoods suffice for sequential convergence. -/
theorem convergesByOpens_iff (B : IndexedBasis I X) (s : Nat → X) (x : X) :
    ConvergesByOpens s x ↔ ∀ i, x ∈ B.sets i →
      ∃ N, ∀ n, N ≤ n → s n ∈ B.sets i := by
  constructor
  · intro h i hi
    exact h _ (B.isOpen i) hi
  · intro h U hU hx
    obtain ⟨i, hi, hiU⟩ := B.exists_subset U hU x hx
    obtain ⟨N, hN⟩ := h i hi
    exact ⟨N, fun n hn => hiU (hN n hn)⟩

end IndexedBasis

/-- Every sequence contained in a set and converging to a point makes that
point positively adherent. This implication needs no logical selection premise. -/
theorem adherentByOpens_of_converges (S : Set X) (s : Nat → X) (x : X)
    (hs : ∀ n, s n ∈ S) (hx : ConvergesByOpens s x) : AdherentByOpens S x := by
  intro U hU hxu
  obtain ⟨N, hN⟩ := hx U hU hxu
  exact ⟨s N, hs N, hN N (Nat.le_refl N)⟩

/-- Continuous maps preserve this open-neighbourhood convergence. -/
theorem ConvergesByOpens.map (f : X → Y) (hf : Continuous f)
    {s : Nat → X} {x : X} (h : ConvergesByOpens s x) :
    ConvergesByOpens (f ∘ s) (f x) := by
  intro U hU hx
  exact h (f ⁻¹' U) (hf.isOpen_preimage U hU) hx

/-- The constant sequence converges directly. -/
theorem convergesByOpens_const (x : X) : ConvergesByOpens (fun _ => x) x := by
  intro U _ hx
  exact ⟨0, fun _ _ => hx⟩

/-- A subsequence with a supplied cofinal index map has the same limit. -/
theorem ConvergesByOpens.subsequence {s : Nat → X} {x : X}
    (h : ConvergesByOpens s x) (r : Nat → Nat)
    (hr : ∀ N, ∃ M, ∀ m, M ≤ m → N ≤ r m) :
    ConvergesByOpens (s ∘ r) x := by
  intro U hU hx
  obtain ⟨N, hN⟩ := h U hU hx
  obtain ⟨M, hM⟩ := hr N
  exact ⟨M, fun m hm => hN (r m) (hM m hm)⟩

/-- Native closure implies positive adherence under explicit excluded middle.
The complement argument does not invoke a witness-producing choice operator. -/
theorem adherentByOpens_of_mem_closure_of_excludedMiddle
    (hem : ∀ P : Prop, P ∨ ¬P) (S : Set X) (x : X) (hx : x ∈ closure S) :
    AdherentByOpens S x := by
  intro U hU hxu
  cases hem (∃ y, y ∈ S ∧ y ∈ U) with
  | inl h => exact h
  | inr h =>
    have heq : (Uᶜ)ᶜ = U := by
      apply Set.ext
      intro y
      constructor
      · intro hy
        cases hem (y ∈ U) with
        | inl hyU => exact hyU
        | inr hyU => exact False.elim (hy hyU)
      · exact fun hy hny => hny hy
    have hc : IsClosed Uᶜ := ⟨heq.symm ▸ hU⟩
    have hs : S ⊆ Uᶜ := fun y hy hu => h ⟨y, hy, hu⟩
    change ∀ F : Set X, (IsClosed F ∧ S ⊆ F) → x ∈ F at hx
    exact False.elim (hx Uᶜ ⟨hc, hs⟩ hxu)

/-- Positive adherence implies native closure under explicit excluded middle. -/
theorem mem_closure_of_adherentByOpens_of_excludedMiddle
    (hem : ∀ P : Prop, P ∨ ¬P) (S : Set X) (x : X) (h : AdherentByOpens S x) :
    x ∈ closure S := by
  change ∀ F : Set X, (IsClosed F ∧ S ⊆ F) → x ∈ F
  intro F hF
  cases hem (x ∈ F) with
  | inl hx => exact hx
  | inr hx =>
    obtain ⟨y, hyS, hyF⟩ := h Fᶜ hF.1.isOpen_compl hx
    exact False.elim (hyF (hF.2 hyS))

theorem mem_closure_iff_adherentByOpens_of_excludedMiddle
    (hem : ∀ P : Prop, P ∨ ¬P) (S : Set X) (x : X) :
    x ∈ closure S ↔ AdherentByOpens S x :=
  ⟨adherentByOpens_of_mem_closure_of_excludedMiddle hem S x,
    mem_closure_of_adherentByOpens_of_excludedMiddle hem S x⟩

/-- The standard basis test for native closure, with its classical logical
step displayed independently of every choice principle. -/
theorem IndexedBasis.mem_closure_iff_of_excludedMiddle
    (B : IndexedBasis I X) (hem : ∀ P : Prop, P ∨ ¬P) (S : Set X) (x : X) :
    x ∈ closure S ↔ ∀ i, x ∈ B.sets i → ∃ y, y ∈ S ∧ y ∈ B.sets i :=
  (mem_closure_iff_adherentByOpens_of_excludedMiddle hem S x).trans
    (B.adherentByOpens_iff S x)

namespace EnumeratedBasis

/-- The conditional n-th neighbourhood: if the basis set contains x, impose
its membership; otherwise impose no condition. This definition uses neither
an excluded-middle proof nor a decidability instance. -/
def conditionalNeighborhood (B : EnumeratedBasis X) (x : X) (n : Nat) : Set X :=
  {y | x ∈ B.sets n → y ∈ B.sets n}

/-- Prefix intersections of the conditional constraints. -/
def decreasingNeighborhood (B : EnumeratedBasis X) (x : X) : Nat → Set X :=
  Nat.rec univ (fun n previous => previous ∩ B.conditionalNeighborhood x n)

@[simp] theorem decreasingNeighborhood_zero (B : EnumeratedBasis X) (x : X) :
    B.decreasingNeighborhood x 0 = univ := rfl

@[simp] theorem decreasingNeighborhood_succ (B : EnumeratedBasis X) (x : X) (n : Nat) :
    B.decreasingNeighborhood x (n + 1) =
      B.decreasingNeighborhood x n ∩ B.conditionalNeighborhood x n := rfl

theorem mem_conditionalNeighborhood (B : EnumeratedBasis X) (x : X) (n : Nat) :
    x ∈ B.conditionalNeighborhood x n := fun h => h

theorem mem_decreasingNeighborhood (B : EnumeratedBasis X) (x : X) (n : Nat) :
    x ∈ B.decreasingNeighborhood x n := by
  induction n with
  | zero => exact mem_univ x
  | succ n ih => exact ⟨ih, B.mem_conditionalNeighborhood x n⟩

/-- Every additional constraint can only shrink the set. -/
theorem decreasingNeighborhood_succ_subset (B : EnumeratedBasis X) (x : X) (n : Nat) :
    B.decreasingNeighborhood x (n + 1) ⊆ B.decreasingNeighborhood x n :=
  fun _ h => h.1

/-- Monotonicity is purely constructive and is proved from the recursive
intersection formula. -/
theorem decreasingNeighborhood_antitone (B : EnumeratedBasis X) (x : X) :
    ∀ {m n : Nat}, m ≤ n →
      B.decreasingNeighborhood x n ⊆ B.decreasingNeighborhood x m := by
  intro m n h
  induction h with
  | refl => exact fun _ hy => hy
  | step h ih => exact fun _ hy => ih hy.1

/-- A conditional constraint at an occupied basis index is exactly that basis
set, proved from the supplied membership witness. -/
theorem conditionalNeighborhood_eq_of_mem (B : EnumeratedBasis X) (x : X) (n : Nat)
    (hx : x ∈ B.sets n) : B.conditionalNeighborhood x n = B.sets n := by
  apply Set.ext
  intro y
  exact ⟨fun h => h hx, fun h _ => h⟩

/-- If the basis set does not contain x, its conditional constraint is univ. -/
theorem conditionalNeighborhood_eq_of_not_mem (B : EnumeratedBasis X) (x : X) (n : Nat)
    (hx : x ∉ B.sets n) : B.conditionalNeighborhood x n = univ := by
  apply Set.ext
  intro y
  exact ⟨fun _ => mem_univ y, fun _ h => False.elim (hx h)⟩

/-- Explicit excluded middle suffices for openness of the conditional set.
No decision object or selector is extracted from that proposition. -/
theorem isOpen_conditionalNeighborhood_of_excludedMiddle (B : EnumeratedBasis X)
    (hem : ∀ P : Prop, P ∨ ¬P) (x : X) (n : Nat) :
    IsOpen (B.conditionalNeighborhood x n) := by
  cases hem (x ∈ B.sets n) with
  | inl hx =>
    rw [B.conditionalNeighborhood_eq_of_mem x n hx]
    exact B.isOpen n
  | inr hx =>
    rw [B.conditionalNeighborhood_eq_of_not_mem x n hx]
    exact isOpen_univ

/-- The decreasing prefix sequence consists of open neighbourhoods, using
only the displayed excluded-middle premise and finite intersections. -/
theorem isOpen_decreasingNeighborhood_of_excludedMiddle (B : EnumeratedBasis X)
    (hem : ∀ P : Prop, P ∨ ¬P) (x : X) (n : Nat) :
    IsOpen (B.decreasingNeighborhood x n) := by
  induction n with
  | zero => exact isOpen_univ
  | succ n ih => exact ih.inter (B.isOpen_conditionalNeighborhood_of_excludedMiddle hem x n)

/-- Every open neighbourhood is refined by a member of this actual sequence.
The refinement proof does not use excluded middle. -/
theorem decreasingNeighborhood_refine (B : EnumeratedBasis X) (x : X)
    (U : Set X) (hU : IsOpen U) (hx : x ∈ U) :
    ∃ n, B.decreasingNeighborhood x n ⊆ U := by
  obtain ⟨i, hi, hiU⟩ := B.exists_subset U hU x hx
  exact ⟨i + 1, fun _ hy => hiU (hy.2 hi)⟩

/-- Points chosen in the successive prefix neighbourhoods converge to x.
Once the actual sequence is supplied, even excluded middle is unnecessary
for this implication. -/
theorem convergesByOpens_of_mem_decreasingNeighborhood (B : EnumeratedBasis X)
    (x : X) (s : Nat → X) (hs : ∀ n, s n ∈ B.decreasingNeighborhood x n) :
    ConvergesByOpens s x := by
  intro U hU hx
  obtain ⟨N, hN⟩ := B.decreasingNeighborhood_refine x U hU hx
  exact ⟨N, fun n hn => hN (B.decreasingNeighborhood_antitone x hn (hs n))⟩

/-- The precise countable selection step: positive adherence supplies each
nonempty intersection, and the explicit NatChoice premise supplies its sequence
of points. No Dependent Choice or unrestricted choice is used. -/
theorem exists_sequence_of_adherentByOpens (B : EnumeratedBasis X)
    (hem : ∀ P : Prop, P ∨ ¬P) (hcc : NatChoice.{u}) (S : Set X) (x : X)
    (hx : AdherentByOpens S x) :
    ∃ s : Nat → X, (∀ n, s n ∈ S) ∧ ConvergesByOpens s x := by
  let A : Nat → Type u := fun n => {y : X // y ∈ S ∧ y ∈ B.decreasingNeighborhood x n}
  have hA : ∀ n, Nonempty (A n) := by
    intro n
    obtain ⟨y, hyS, hyn⟩ := hx _
      (B.isOpen_decreasingNeighborhood_of_excludedMiddle hem x n)
      (B.mem_decreasingNeighborhood x n)
    exact ⟨⟨y, hyS, hyn⟩⟩
  obtain ⟨a⟩ := hcc A hA
  exact ⟨fun n => (a n).val, fun n => (a n).property.1,
    B.convergesByOpens_of_mem_decreasingNeighborhood x _ (fun n => (a n).property.2)⟩

/-- The sequential characterization of native closure under the two displayed
logical premises. The space and its enumerated basis are arbitrary. -/
theorem mem_closure_iff_exists_sequence (B : EnumeratedBasis X)
    (hem : ∀ P : Prop, P ∨ ¬P) (hcc : NatChoice.{u}) (S : Set X) (x : X) :
    x ∈ closure S ↔ ∃ s : Nat → X, (∀ n, s n ∈ S) ∧ ConvergesByOpens s x := by
  constructor
  · intro hx
    exact B.exists_sequence_of_adherentByOpens hem hcc S x
      (adherentByOpens_of_mem_closure_of_excludedMiddle hem S x hx)
  · rintro ⟨s, hs, hx⟩
    exact mem_closure_of_adherentByOpens_of_excludedMiddle hem S x
      (adherentByOpens_of_converges S s x hs hx)

end EnumeratedBasis

/-- Native second countability supplies the basis only inside this existential
proof. Its conversion needs no further countable-choice premise. -/
theorem mem_closure_iff_exists_sequence_of_secondCountable [SecondCountableTopology X]
    (hem : ∀ P : Prop, P ∨ ¬P) (hcc : NatChoice.{u}) (S : Set X) (x : X) :
    x ∈ closure S ↔ ∃ s : Nat → X, (∀ n, s n ∈ S) ∧ ConvergesByOpens s x := by
  obtain ⟨B⟩ := nonempty_enumeratedBasis_of_secondCountable (X := X)
  exact B.mem_closure_iff_exists_sequence hem hcc S x

end Lee.Topology.ChoiceFree
end -- Close the original anonymous public section.
end LeeChoiceFreePart33

/-! Part 34: Lee.Topology.ChoiceFreeSequentialContinuity
Source SHA256: 244ba213efed94a98ee24bc4f6cad0fdc92deda52d4e092ff39465b12c616467
-/
section LeeChoiceFreePart34




/-!
# Closed sets and continuity tested by sequences

The source basis and every selection principle are displayed. Convergence means
membership eventually in every open neighbourhood. Countable Choice is used
only to obtain a sequence at an adherent point, through the preceding module.
The target topology is arbitrary. No filter-based sequential-space instance is
asserted and no global classical or choice instance is installed.
-/

@[expose] public section
set_option autoImplicit false
namespace Lee.Topology.ChoiceFree

open Set
open Lee.Constructive.CountableChoiceBoundary

universe u v w
variable {X : Type u} {Y : Type v} {Z : Type w}
variable [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]

/-- A set contains the limits of all its actual convergent sequences. -/
def SequentiallyClosedByOpens (S : Set X) : Prop :=
  ∀ s : Nat → X, (∀ n, s n ∈ S) → ∀ x, ConvergesByOpens s x → x ∈ S

/-- Preservation of actual sequences and their specified limits. -/
def SequentiallyContinuousByOpens (f : X → Y) : Prop :=
  ∀ s : Nat → X, ∀ x, ConvergesByOpens s x → ConvergesByOpens (f ∘ s) (f x)

/-- Continuity preserves convergence without any additional logical premise. -/
theorem sequentiallyContinuousByOpens_of_continuous (f : X → Y) (hf : Continuous f) :
    SequentiallyContinuousByOpens f :=
  fun _ _ h => h.map f hf

/-- Sequential continuity is closed under composition without selection. -/
theorem SequentiallyContinuousByOpens.comp {f : X → Y} {g : Y → Z}
    (hg : SequentiallyContinuousByOpens g) (hf : SequentiallyContinuousByOpens f) :
    SequentiallyContinuousByOpens (g ∘ f) :=
  fun s x h => hg (f ∘ s) (f x) (hf s x h)

/-- A native closed set contains sequential limits under the displayed
classical logical premise. No countable selection occurs in this direction. -/
theorem sequentiallyClosedByOpens_of_isClosed
    (hem : ∀ P : Prop, P ∨ ¬P) (S : Set X) (hS : IsClosed S) :
    SequentiallyClosedByOpens S := by
  intro s hs x hx
  cases hem (x ∈ S) with
  | inl h => exact h
  | inr h =>
    obtain ⟨N, hN⟩ := hx Sᶜ hS.isOpen_compl h
    exact False.elim (hN N (Nat.le_refl N) (hs N))

/-- A sequentially continuous map preserves sequential closedness under
preimages, directly from the definitions. -/
theorem SequentiallyContinuousByOpens.preimage {f : X → Y}
    (hf : SequentiallyContinuousByOpens f) (S : Set Y)
    (hS : SequentiallyClosedByOpens S) : SequentiallyClosedByOpens (f ⁻¹' S) :=
  fun s hs x hx => hS (f ∘ s) hs (f x) (hf s x hx)

/-- If every positively adherent point lies in S, its complement is open.
The two classical case splits are made explicit through hem. -/
theorem isClosed_of_adherentByOpens
    (hem : ∀ P : Prop, P ∨ ¬P) (S : Set X)
    (hS : ∀ x, AdherentByOpens S x → x ∈ S) : IsClosed S := by
  constructor
  apply isOpen_of_open_neighborhoods
  intro x hx
  cases hem (∃ U : Set X, IsOpen U ∧ x ∈ U ∧ U ⊆ Sᶜ) with
  | inl h => exact h
  | inr h =>
    apply False.elim
    apply hx
    apply hS x
    intro U hU hxu
    cases hem (∃ y, y ∈ S ∧ y ∈ U) with
    | inl hy => exact hy
    | inr hy =>
      exact False.elim (h ⟨U, hU, hxu, fun y hyU hyS => hy ⟨y, hyS, hyU⟩⟩)

namespace EnumeratedBasis

/-- Sequential closedness implies native closedness. The only sequence
selection is the explicitly assumed NatChoice theorem at each adherent point. -/
theorem isClosed_of_sequentiallyClosed (B : EnumeratedBasis X)
    (hem : ∀ P : Prop, P ∨ ¬P) (hcc : NatChoice.{u}) (S : Set X)
    (hS : SequentiallyClosedByOpens S) : IsClosed S := by
  apply isClosed_of_adherentByOpens hem S
  intro x hx
  obtain ⟨s, hs, hlim⟩ := B.exists_sequence_of_adherentByOpens hem hcc S x hx
  exact hS s hs x hlim

theorem isClosed_iff_sequentiallyClosed (B : EnumeratedBasis X)
    (hem : ∀ P : Prop, P ∨ ¬P) (hcc : NatChoice.{u}) (S : Set X) :
    IsClosed S ↔ SequentiallyClosedByOpens S :=
  ⟨sequentiallyClosedByOpens_of_isClosed hem S,
    B.isClosed_of_sequentiallyClosed hem hcc S⟩

/-- Sequential continuity implies native continuity for a source with an
actual enumerated basis. No basis or separation assumption is made on Y. -/
theorem continuous_of_sequentiallyContinuous (B : EnumeratedBasis X)
    (hem : ∀ P : Prop, P ∨ ¬P) (hcc : NatChoice.{u}) (f : X → Y)
    (hf : SequentiallyContinuousByOpens f) : Continuous f := by
  constructor
  intro U hU
  have hdouble : Uᶜᶜ = U := by
    apply Set.ext
    intro y
    constructor
    · intro hy
      cases hem (y ∈ U) with
      | inl h => exact h
      | inr h => exact False.elim (hy h)
    · exact fun hy hny => hny hy
  have hUc : IsClosed Uᶜ := ⟨hdouble.symm ▸ hU⟩
  have hp : IsClosed (f ⁻¹' Uᶜ) := B.isClosed_of_sequentiallyClosed hem hcc _
    (hf.preimage Uᶜ (sequentiallyClosedByOpens_of_isClosed hem Uᶜ hUc))
  have heq : (f ⁻¹' Uᶜ)ᶜ = f ⁻¹' U := by
    apply Set.ext
    intro x
    constructor
    · intro hx
      cases hem (f x ∈ U) with
      | inl h => exact h
      | inr h => exact False.elim (hx h)
    · exact fun hx hnx => hnx hx
  exact heq ▸ hp.isOpen_compl

theorem continuous_iff_sequentiallyContinuous (B : EnumeratedBasis X)
    (hem : ∀ P : Prop, P ∨ ¬P) (hcc : NatChoice.{u}) (f : X → Y) :
    Continuous f ↔ SequentiallyContinuousByOpens f :=
  ⟨sequentiallyContinuousByOpens_of_continuous f,
    B.continuous_of_sequentiallyContinuous hem hcc f⟩

end EnumeratedBasis

/-- The basis is supplied by native second countability inside the proof. -/
theorem isClosed_iff_sequentiallyClosed_of_secondCountable [SecondCountableTopology X]
    (hem : ∀ P : Prop, P ∨ ¬P) (hcc : NatChoice.{u}) (S : Set X) :
    IsClosed S ↔ SequentiallyClosedByOpens S := by
  obtain ⟨B⟩ := nonempty_enumeratedBasis_of_secondCountable (X := X)
  exact B.isClosed_iff_sequentiallyClosed hem hcc S

/-- A native second-countable source has the sequence criterion for native
continuity under the displayed logical premises, with arbitrary target space. -/
theorem continuous_iff_sequentiallyContinuous_of_secondCountable [SecondCountableTopology X]
    (hem : ∀ P : Prop, P ∨ ¬P) (hcc : NatChoice.{u}) (f : X → Y) :
    Continuous f ↔ SequentiallyContinuousByOpens f := by
  obtain ⟨B⟩ := nonempty_enumeratedBasis_of_secondCountable (X := X)
  exact B.continuous_iff_sequentiallyContinuous hem hcc f

end Lee.Topology.ChoiceFree
end -- Close the original anonymous public section.
end LeeChoiceFreePart34

/-! Part 35: Lee.Topology.ChoiceFreeFirstCountableSequences
Source SHA256: 739adecd919a9f0239491a7f5a0359cfff520045569262ff4a674c1ef4e27c7a
-/
section LeeChoiceFreePart35




/-!
# Sequence criteria from pointwise first countability

An actual enumerated open-neighborhood basis at one point gives actual nested
open neighborhoods without excluded middle or choice. NatChoice alone turns
positive adherence into a convergent sequence. The native closure, interior,
closedness, openness and continuity criteria retain explicit excluded middle.

Pointwise existence of local bases is sufficient for the global conclusions;
no simultaneous family of local bases is selected. The native filter-based
FirstCountableTopology class is not asserted here. A bridge from the earlier
injectively-countable open-neighborhood interface uses explicit excluded
middle and code-fibre intersections, but no Countable Choice.
-/

@[expose] public section
set_option autoImplicit false
namespace Lee.Topology.ChoiceFree

open Set
open Lee.Constructive.CountableChoiceBoundary

universe u v w
variable {X : Type u} {Y : Type v}
variable [TopologicalSpace X] [TopologicalSpace Y]

/-- Actual enumerated open neighborhoods refining every open neighborhood
of a specified point. Repetition and the whole space are permitted. -/
structure EnumeratedNeighborhoodBasis (x : X) where
  sets : Nat → Set X
  isOpen : ∀ n, IsOpen (sets n)
  mem : ∀ n, x ∈ sets n
  exists_subset : ∀ U : Set X, IsOpen U → x ∈ U → ∃ n, sets n ⊆ U

/-- First countability in a pointwise enumerated open-neighborhood formulation.
This proposition does not select a simultaneous family of local bases. -/
def FirstCountableByOpens (X : Type u) [TopologicalSpace X] : Prop :=
  ∀ x : X, Nonempty (EnumeratedNeighborhoodBasis x)

namespace EnumeratedNeighborhoodBasis

variable {x : X}

/-- Prefix intersections; the zero-th neighborhood is the whole space. -/
def decreasing (B : EnumeratedNeighborhoodBasis x) : Nat → Set X :=
  Nat.rec univ (fun n previous => previous ∩ B.sets n)

@[simp] theorem decreasing_zero (B : EnumeratedNeighborhoodBasis x) :
    B.decreasing 0 = univ := rfl

@[simp] theorem decreasing_succ (B : EnumeratedNeighborhoodBasis x) (n : Nat) :
    B.decreasing (n + 1) = B.decreasing n ∩ B.sets n := rfl

theorem isOpen_decreasing (B : EnumeratedNeighborhoodBasis x) (n : Nat) :
    IsOpen (B.decreasing n) := by
  induction n with
  | zero => exact isOpen_univ
  | succ n ih => exact ih.inter (B.isOpen n)

theorem mem_decreasing (B : EnumeratedNeighborhoodBasis x) (n : Nat) :
    x ∈ B.decreasing n := by
  induction n with
  | zero => exact mem_univ x
  | succ n ih => exact ⟨ih, B.mem n⟩

theorem decreasing_antitone (B : EnumeratedNeighborhoodBasis x) :
    ∀ {m n : Nat}, m ≤ n → B.decreasing n ⊆ B.decreasing m := by
  intro m n h
  induction h with
  | refl => exact fun _ hy => hy
  | step h ih => exact fun _ hy => ih hy.1

theorem decreasing_refine (B : EnumeratedNeighborhoodBasis x)
    (U : Set X) (hU : IsOpen U) (hx : x ∈ U) :
    ∃ n, B.decreasing n ⊆ U := by
  obtain ⟨i, hi⟩ := B.exists_subset U hU hx
  exact ⟨i + 1, fun _ hy => hi hy.2⟩

/-- An actual nested open-neighborhood basis, without any logical premise. -/
def nested (B : EnumeratedNeighborhoodBasis x) : EnumeratedNeighborhoodBasis x where
  sets := B.decreasing
  isOpen := B.isOpen_decreasing
  mem := B.mem_decreasing
  exists_subset := B.decreasing_refine

/-- Actual points in the successive prefix neighborhoods converge. -/
theorem converges_of_mem_decreasing (B : EnumeratedNeighborhoodBasis x)
    (s : Nat → X) (hs : ∀ n, s n ∈ B.decreasing n) : ConvergesByOpens s x := by
  intro U hU hx
  obtain ⟨N, hN⟩ := B.decreasing_refine U hU hx
  exact ⟨N, fun n hn => hN (B.decreasing_antitone hn (hs n))⟩

/-- Countable Choice alone selects a sequence from positive adherence, since
openness and point membership of the local basis are already supplied. -/
theorem exists_sequence_of_adherent (B : EnumeratedNeighborhoodBasis x)
    (hcc : NatChoice.{u}) (S : Set X) (hx : AdherentByOpens S x) :
    ∃ s : Nat → X, (∀ n, s n ∈ S) ∧ ConvergesByOpens s x := by
  let A : Nat → Type u := fun n => {y : X // y ∈ S ∧ y ∈ B.decreasing n}
  have hA : ∀ n, Nonempty (A n) := by
    intro n
    obtain ⟨y, hyS, hyn⟩ := hx _ (B.isOpen_decreasing n) (B.mem_decreasing n)
    exact ⟨⟨y, hyS, hyn⟩⟩
  obtain ⟨a⟩ := hcc A hA
  exact ⟨fun n => (a n).val, fun n => (a n).property.1,
    B.converges_of_mem_decreasing _ (fun n => (a n).property.2)⟩

theorem adherent_iff_exists_sequence (B : EnumeratedNeighborhoodBasis x)
    (hcc : NatChoice.{u}) (S : Set X) :
    AdherentByOpens S x ↔ ∃ s : Nat → X, (∀ n, s n ∈ S) ∧ ConvergesByOpens s x :=
  ⟨B.exists_sequence_of_adherent hcc S,
    fun ⟨s, hs, hx⟩ => adherentByOpens_of_converges S s x hs hx⟩

/-- The native closure sequence criterion at one first-countable point. -/
theorem mem_closure_iff_exists_sequence (B : EnumeratedNeighborhoodBasis x)
    (hem : ∀ P : Prop, P ∨ ¬P) (hcc : NatChoice.{u}) (S : Set X) :
    x ∈ closure S ↔ ∃ s : Nat → X, (∀ n, s n ∈ S) ∧ ConvergesByOpens s x :=
  (mem_closure_iff_adherentByOpens_of_excludedMiddle hem S x).trans
    (B.adherent_iff_exists_sequence hcc S)

end EnumeratedNeighborhoodBasis

/-- Interior membership forces eventual membership for every convergent
sequence, in any space and without any additional logical premise. -/
theorem eventually_mem_of_mem_interior {S : Set X} {x : X}
    (hx : x ∈ interior S) (s : Nat → X) (hs : ConvergesByOpens s x) :
    ∃ N, ∀ n, N ≤ n → s n ∈ S := by
  obtain ⟨U, ⟨hU, hUS⟩, hxU⟩ := hx
  obtain ⟨N, hN⟩ := hs U hU hxU
  exact ⟨N, fun n hn => hUS (hN n hn)⟩

namespace EnumeratedNeighborhoodBasis

variable {x : X}

/-- If x is not interior to S, classical logic gives positive adherence to its
complement. The sequence then uses only the displayed NatChoice premise. -/
theorem mem_interior_of_sequences_eventually_mem (B : EnumeratedNeighborhoodBasis x)
    (hem : ∀ P : Prop, P ∨ ¬P) (hcc : NatChoice.{u}) (S : Set X)
    (hS : ∀ s : Nat → X, ConvergesByOpens s x → ∃ N, ∀ n, N ≤ n → s n ∈ S) :
    x ∈ interior S := by
  cases hem (x ∈ interior S) with
  | inl hx => exact hx
  | inr hx =>
    have ha : AdherentByOpens Sᶜ x := by
      intro U hU hxU
      cases hem (∃ y, y ∈ Sᶜ ∧ y ∈ U) with
      | inl hy => exact hy
      | inr hy =>
        have hUS : U ⊆ S := by
          intro y hyU
          cases hem (y ∈ S) with
          | inl hyS => exact hyS
          | inr hyS => exact False.elim (hy ⟨y, hyS, hyU⟩)
        exact False.elim (hx ⟨U, ⟨hU, hUS⟩, hxU⟩)
    obtain ⟨s, hs, hlim⟩ := B.exists_sequence_of_adherent hcc Sᶜ ha
    obtain ⟨N, hN⟩ := hS s hlim
    exact False.elim (hs N (hN N (Nat.le_refl N)))

/-- The interior part of the Sequence Lemma, at a single point with an actual
local basis. The target set is arbitrary. -/
theorem mem_interior_iff_sequences_eventually_mem (B : EnumeratedNeighborhoodBasis x)
    (hem : ∀ P : Prop, P ∨ ¬P) (hcc : NatChoice.{u}) (S : Set X) :
    x ∈ interior S ↔
      ∀ s : Nat → X, ConvergesByOpens s x → ∃ N, ∀ n, N ≤ n → s n ∈ S :=
  ⟨fun hx s hs => eventually_mem_of_mem_interior hx s hs,
    B.mem_interior_of_sequences_eventually_mem hem hcc S⟩

end EnumeratedNeighborhoodBasis

/-- Native closedness from sequences under pointwise existence of local bases.
Each basis is opened only inside the proof at its one point. -/
theorem isClosed_of_sequentiallyClosed_of_firstCountableByOpens
    (hB : FirstCountableByOpens X) (hem : ∀ P : Prop, P ∨ ¬P)
    (hcc : NatChoice.{u}) (S : Set X) (hS : SequentiallyClosedByOpens S) :
    IsClosed S := by
  apply isClosed_of_adherentByOpens hem S
  intro x hx
  obtain ⟨B⟩ := hB x
  obtain ⟨s, hs, hlim⟩ := B.exists_sequence_of_adherent hcc S hx
  exact hS s hs x hlim

theorem isClosed_iff_sequentiallyClosed_of_firstCountableByOpens
    (hB : FirstCountableByOpens X) (hem : ∀ P : Prop, P ∨ ¬P)
    (hcc : NatChoice.{u}) (S : Set X) :
    IsClosed S ↔ SequentiallyClosedByOpens S :=
  ⟨sequentiallyClosedByOpens_of_isClosed hem S,
    isClosed_of_sequentiallyClosed_of_firstCountableByOpens hB hem hcc S⟩

/-- The open-set part of the Sequence Lemma. No global selection of local bases
is made from the pointwise first-countability proposition. -/
theorem isOpen_iff_sequences_eventually_mem_of_firstCountableByOpens
    (hB : FirstCountableByOpens X) (hem : ∀ P : Prop, P ∨ ¬P)
    (hcc : NatChoice.{u}) (S : Set X) :
    IsOpen S ↔ ∀ x ∈ S, ∀ s : Nat → X, ConvergesByOpens s x →
      ∃ N, ∀ n, N ≤ n → s n ∈ S := by
  constructor
  · intro hS x hx s hs
    exact hs S hS hx
  · intro hS
    apply isOpen_of_open_neighborhoods
    intro x hx
    obtain ⟨B⟩ := hB x
    have hi := B.mem_interior_of_sequences_eventually_mem hem hcc S (hS x hx)
    obtain ⟨U, ⟨hU, hUS⟩, hxU⟩ := hi
    exact ⟨U, hU, hxU, hUS⟩

/-- A pointwise first-countable source satisfies the converse sequence
criterion for native continuity; the target space is arbitrary. -/
theorem continuous_of_sequentiallyContinuous_of_firstCountableByOpens
    (hB : FirstCountableByOpens X) (hem : ∀ P : Prop, P ∨ ¬P)
    (hcc : NatChoice.{u}) (f : X → Y) (hf : SequentiallyContinuousByOpens f) :
    Continuous f := by
  constructor
  intro U hU
  apply (isOpen_iff_sequences_eventually_mem_of_firstCountableByOpens hB hem hcc _).2
  intro x hx s hs
  exact hf s x hs U hU hx

theorem continuous_iff_sequentiallyContinuous_of_firstCountableByOpens
    (hB : FirstCountableByOpens X) (hem : ∀ P : Prop, P ∨ ¬P)
    (hcc : NatChoice.{u}) (f : X → Y) :
    Continuous f ↔ SequentiallyContinuousByOpens f :=
  ⟨sequentiallyContinuousByOpens_of_continuous f,
    continuous_of_sequentiallyContinuous_of_firstCountableByOpens hB hem hcc f⟩

/-- Countably indexed open neighborhoods can be enumerated by intersections
of code fibres. A vacant code gives the whole space. Excluded middle is used
only to prove openness of each fibre intersection; no decoder is selected. -/
theorem nonempty_enumeratedNeighborhoodBasis_of_countable
    (hem : ∀ P : Prop, P ∨ ¬P) (x : X)
    (h : HasCountableNeighborhoodBasis.{u,w} x) :
    Nonempty (EnumeratedNeighborhoodBasis x) := by
  obtain ⟨I, V, hI, hV, hRefine⟩ := h
  obtain ⟨e, he⟩ := hI.exists_injective_nat'
  let E : Nat → Set X := fun n => {y | ∀ i, e i = n → y ∈ V i}
  have hOpen : ∀ n, IsOpen (E n) := by
    intro n
    cases hem (∃ i, e i = n) with
    | inl hi =>
      obtain ⟨i, hi⟩ := hi
      have hEq : E n = V i := by
        apply Set.ext
        intro y
        constructor
        · exact fun hy => hy i hi
        · intro hy j hj
          have hji : j = i := he (hj.trans hi.symm)
          exact hji.symm ▸ hy
      exact hEq.symm ▸ (hV i).1
    | inr hi =>
      have hEq : E n = univ := by
        apply Set.ext
        intro y
        exact ⟨fun _ => mem_univ y, fun _ i hi' => False.elim (hi ⟨i, hi'⟩)⟩
      exact hEq.symm ▸ isOpen_univ
  refine ⟨{
    sets := E
    isOpen := hOpen
    mem := fun _ i _ => (hV i).2
    exists_subset := ?_ }⟩
  intro U hU hx
  obtain ⟨i, hi⟩ := hRefine U hU hx
  exact ⟨e i, fun y hy => hi (hy i rfl)⟩

/-- The pointwise injectively-countable formulation gives the pointwise
Nat-indexed formulation under explicit excluded middle, with no choice. -/
theorem firstCountableByOpens_of_countableNeighborhoodBases
    (hem : ∀ P : Prop, P ∨ ¬P)
    (h : ∀ x : X, HasCountableNeighborhoodBasis.{u,w} x) :
    FirstCountableByOpens X :=
  fun x => nonempty_enumeratedNeighborhoodBasis_of_countable hem x (h x)

/-- An actual Nat-indexed local basis has an injectively countable index in
any specified index universe. No countability or inverse is selected. -/
theorem EnumeratedNeighborhoodBasis.hasCountableNeighborhoodBasis {x : X}
    (B : EnumeratedNeighborhoodBasis x) : HasCountableNeighborhoodBasis.{u,w} x := by
  have hc : Countable (ULift.{w} Nat) :=
    ⟨⟨ULift.down, fun _ _ h => ULift.ext _ _ h⟩⟩
  refine ⟨ULift.{w} Nat, fun n => B.sets n.down, hc,
    fun n => ⟨B.isOpen n.down, B.mem n.down⟩, ?_⟩
  intro U hU hx
  obtain ⟨n, hn⟩ := B.exists_subset U hU hx
  exact ⟨⟨n⟩, hn⟩

/-- The two pointwise open-neighborhood formulations of first countability
agree under explicit excluded middle, without a Countable Choice premise. -/
theorem firstCountableByOpens_iff_countableNeighborhoodBases
    (hem : ∀ P : Prop, P ∨ ¬P) :
    FirstCountableByOpens X ↔ ∀ x : X, HasCountableNeighborhoodBasis.{u,w} x := by
  constructor
  · intro h x
    obtain ⟨B⟩ := h x
    exact B.hasCountableNeighborhoodBasis
  · exact firstCountableByOpens_of_countableNeighborhoodBases hem

/-- An actual global basis supplies an actual local basis through its already
proved conditional-prefix construction; this direction retains explicit EM. -/
def EnumeratedBasis.neighborhoodBasis (B : EnumeratedBasis X)
    (hem : ∀ P : Prop, P ∨ ¬P) (x : X) : EnumeratedNeighborhoodBasis x where
  sets := B.decreasingNeighborhood x
  isOpen := B.isOpen_decreasingNeighborhood_of_excludedMiddle hem x
  mem := B.mem_decreasingNeighborhood x
  exists_subset := B.decreasingNeighborhood_refine x

theorem firstCountableByOpens_of_enumeratedBasis (B : EnumeratedBasis X)
    (hem : ∀ P : Prop, P ∨ ¬P) : FirstCountableByOpens X :=
  fun x => ⟨B.neighborhoodBasis hem x⟩

theorem firstCountableByOpens_of_secondCountable [SecondCountableTopology X]
    (hem : ∀ P : Prop, P ∨ ¬P) : FirstCountableByOpens X := by
  obtain ⟨B⟩ := nonempty_enumeratedBasis_of_secondCountable (X := X)
  exact firstCountableByOpens_of_enumeratedBasis B hem

end Lee.Topology.ChoiceFree
end -- Close the original anonymous public section.
end LeeChoiceFreePart35

/-! Part 36: Lee.Topology.CountableNativeConsequences
Source SHA256: 28b0012ebcc4b5c5435d5ae259713960a0542eebe604f9299f173d1b68dd2565
-/
section LeeChoiceFreePart36






/-!
# Native countability consequences with searchable image data

Native injection-based countability of a range follows from the actual search
construction. The decisions required to perform that search remain visible.
No global decidable-equality or classical instance is installed. In particular,
these results do not assert that every range of a sequence is countable without
any further data.
-/

@[expose] public section
set_option autoImplicit false
namespace Lee.Topology.ChoiceFree

open Set
open Lee.Constructive.CountableChoiceBoundary

universe u

variable {X : Type u} [t : TopologicalSpace X]

namespace EnumeratedBasis

/-- The actual sequence generates the given topology. This equality does not
need native countability of its image. -/
theorem eq_generateFrom (B : EnumeratedBasis X) :
    t = TopologicalSpace.generateFrom (Set.range B.sets) := by
  apply TopologicalSpace.ext
  funext U
  apply propext
  constructor
  · intro hU
    apply @isOpen_of_open_neighborhoods X
      (TopologicalSpace.generateFrom (Set.range B.sets)) U
    intro x hx
    obtain ⟨n, hn, hnU⟩ := B.exists_subset U hU x hx
    exact ⟨B.sets n, TopologicalSpace.GenerateOpen.basic _ ⟨n, rfl⟩, hn, hnU⟩
  · intro hU
    change TopologicalSpace.GenerateOpen (Set.range B.sets) U at hU
    induction hU with
    | basic V hV =>
      obtain ⟨n, rfl⟩ := hV
      exact B.isOpen n
    | univ => exact t.isOpen_univ
    | inter U V _ _ hU hV => exact t.isOpen_inter U V hU hV
    | sUnion C _ hC => exact t.isOpen_sUnion C hC

/-- A supplied proof of native range countability is enough for the native
second-countability class, without any further selection. -/
theorem secondCountable_of_countableRange (B : EnumeratedBasis X)
    (hc : (Set.range B.sets).Countable) : SecondCountableTopology X :=
  ⟨⟨Set.range B.sets, hc, B.eq_generateFrom⟩⟩

/-- The reverse native second-countability bridge when comparisons between a
basis element and an arbitrary set are supplied as actual decision data. -/
theorem secondCountable_of_decidableComparisons (B : EnumeratedBasis X)
    (dec : ∀ n U, Decidable (B.sets n = U)) : SecondCountableTopology X :=
  B.secondCountable_of_countableRange
    (Lee.Constructive.CountableImage.countable_nat_range B.sets dec)

theorem secondCountable_of_decidableEq [DecidableEq (Set X)]
    (B : EnumeratedBasis X) : SecondCountableTopology X :=
  B.secondCountable_of_decidableComparisons (fun _ _ => inferInstance)

/-- With supplied set-equality decisions, the enumerated and native notions
are equivalent. The decisions are not inferred from excluded middle. -/
theorem nonempty_iff_secondCountable_of_decidableEq [DecidableEq (Set X)] :
    Nonempty (EnumeratedBasis X) ↔ SecondCountableTopology X := by
  constructor
  · rintro ⟨B⟩
    exact B.secondCountable_of_decidableEq
  · intro h
    let : SecondCountableTopology X := h
    exact nonempty_enumeratedBasis_of_secondCountable

end EnumeratedBasis

/-- Empty spaces are natively separable without any equality decisions. -/
theorem separableSpace_of_isEmpty (he : IsEmpty X) : TopologicalSpace.SeparableSpace X := by
  have hc : (∅ : Set X).Countable :=
    ⟨⟨fun x => False.elim x.property, fun x => False.elim x.property⟩⟩
  exact ⟨⟨∅, hc, fun x => False.elim (he.false x)⟩⟩

/-- An actual dense sequence with decidable equality of values supplies the
native separability class by an explicit least-code injection of its range. -/
theorem separableSpace_of_dense_sequence [DecidableEq X]
    (f : Nat → X) (hf : DenseRange f) : TopologicalSpace.SeparableSpace X :=
  ⟨⟨Set.range f, Lee.Constructive.CountableImage.countable_nat_range_of_decidableEq f, hf⟩⟩

/-- The same bridge for a dense map on any actual encoded source. -/
theorem separableSpace_of_dense_encoded_map {I : Type*} [Encodable I] [DecidableEq X]
    (f : I → X) (hf : DenseRange f) : TopologicalSpace.SeparableSpace X :=
  ⟨⟨Set.range f, Lee.Constructive.CountableImage.countable_range f, hf⟩⟩

/-- Native separability from an actual basis, under the displayed countable
selection, classical logical, and equality-decision hypotheses. -/
theorem EnumeratedBasis.separableSpace_of_natChoice [DecidableEq X]
    (B : EnumeratedBasis X) (hcc : NatChoice.{u})
    (hem : ∀ P : Prop, P ∨ ¬P) (hne : Nonempty X) :
    TopologicalSpace.SeparableSpace X := by
  obtain ⟨f, hf⟩ := B.exists_dense_sequence_of_natChoice hcc hem hne
  exact separableSpace_of_dense_sequence f hf

/-- Native second countability feeds the preceding conditional separability
construction without selecting a global canonical basis. -/
theorem separableSpace_of_secondCountable_natChoice [SecondCountableTopology X]
    [DecidableEq X] (hcc : NatChoice.{u}) (hem : ∀ P : Prop, P ∨ ¬P)
    (hne : Nonempty X) : TopologicalSpace.SeparableSpace X := by
  obtain ⟨B⟩ := nonempty_enumeratedBasis_of_secondCountable (X := X)
  exact B.separableSpace_of_natChoice hcc hem hne

/-- The nonempty-space hypothesis can be removed with the already displayed
excluded-middle premise; the empty case is constructed separately. -/
theorem EnumeratedBasis.separableSpace_of_natChoice_or_empty [DecidableEq X]
    (B : EnumeratedBasis X) (hcc : NatChoice.{u})
    (hem : ∀ P : Prop, P ∨ ¬P) : TopologicalSpace.SeparableSpace X := by
  cases hem (Nonempty X) with
  | inl hne => exact B.separableSpace_of_natChoice hcc hem hne
  | inr hne => exact separableSpace_of_isEmpty ⟨fun x => hne ⟨x⟩⟩

theorem separableSpace_of_secondCountable_natChoice_or_empty
    [SecondCountableTopology X] [DecidableEq X]
    (hcc : NatChoice.{u}) (hem : ∀ P : Prop, P ∨ ¬P) :
    TopologicalSpace.SeparableSpace X := by
  obtain ⟨B⟩ := nonempty_enumeratedBasis_of_secondCountable (X := X)
  exact B.separableSpace_of_natChoice_or_empty hcc hem

end Lee.Topology.ChoiceFree
end -- Close the original anonymous public section.
end LeeChoiceFreePart36

