module
public import Lee.Constructive.ChoiceBoundary
public import Mathlib.Algebra.BigOperators.Group.List.Basic
public import Mathlib.Algebra.Field.Defs
public import Mathlib.Algebra.Lie.Subalgebra
public import Mathlib.Data.Set.Countable
public import Mathlib.Data.Finite.Defs
public import Mathlib.Data.List.FinRange
public import Mathlib.Data.List.Nodup
public import Mathlib.Data.Nat.Cast.Field
public import Mathlib.Data.Nat.Factorial.Basic
public import Mathlib.Data.Sigma.Basic
public import Mathlib.GroupTheory.Perm.Basic
public import Mathlib.LinearAlgebra.BilinearForm.Properties
public import Mathlib.LinearAlgebra.Multilinear.Basic
public import Mathlib.LinearAlgebra.Prod
public import Mathlib.Tactic.Abel
public import Mathlib.Topology.ContinuousMap.Basic
public import Mathlib.Topology.Defs.Induced
public import Mathlib.Topology.Homeomorph.Defs
set_option autoImplicit false
set_option Elab.async false

/-! Part 2: Lee.Topology.ChoiceFreeTopology
Source SHA256: 02e31570bf02c38b6a0c568184b0aac9916de90b3d4bae6c1ca62dc5b7bd2392
-/
section LeeChoiceFreePart02




/-!
# Choice-free induced and coinduced topologies

These are ordinary `TopologicalSpace` structures with exactly the usual open-set
predicates. The union axioms use all available witnesses instead of choosing one
witness for each set. In particular these definitions do not use the proof fields
of Mathlib's currently Choice-dependent `TopologicalSpace.induced` and `.coinduced`.
No global topology instance is replaced. Compatibility with the native definitions
is stated in a separate module because mentioning those definitions in a theorem's
type already imports their transitive axioms.
-/

@[expose] public section

namespace Lee.Topology.ChoiceFree

open Set

universe u v w

variable {X : Type u} {Y : Type v} {Z : Type w}

/-- The final topology, constructed without choosing any witnesses. -/
@[instance_reducible] def coinducedTopology (f : X → Y) (t : TopologicalSpace X) : TopologicalSpace Y where
  IsOpen U := t.IsOpen (f ⁻¹' U)
  isOpen_univ := t.isOpen_univ
  isOpen_inter _ _ hU hV := t.isOpen_inter _ _ hU hV
  isOpen_sUnion S h := by
    have H := t.isOpen_sUnion ((fun U => f ⁻¹' U) '' S) (by
      intro V hV
      obtain ⟨U, hU, rfl⟩ := hV
      exact h U hU)
    have heq : ⋃₀ ((fun U => f ⁻¹' U) '' S) = f ⁻¹' ⋃₀ S := by
      apply Set.ext
      intro x
      constructor
      · rintro ⟨V, ⟨U, hU, rfl⟩, hx⟩
        exact ⟨U, hU, hx⟩
      · rintro ⟨U, hU, hx⟩
        exact ⟨f ⁻¹' U, ⟨U, hU, rfl⟩, hx⟩
    exact heq ▸ H

/-- The initial topology, taking a union of all suitable witnesses. -/
@[instance_reducible] def inducedTopology (f : X → Y) (t : TopologicalSpace Y) : TopologicalSpace X where
  IsOpen U := ∃ V, t.IsOpen V ∧ f ⁻¹' V = U
  isOpen_univ := ⟨Set.univ, t.isOpen_univ, rfl⟩
  isOpen_inter := by
    rintro U V ⟨U', hU', rfl⟩ ⟨V', hV', rfl⟩
    exact ⟨U' ∩ V', t.isOpen_inter _ _ hU' hV', rfl⟩
  isOpen_sUnion S h := by
    let T : Set (Set Y) := {V | t.IsOpen V ∧ f ⁻¹' V ∈ S}
    refine ⟨⋃₀ T, t.isOpen_sUnion T (fun V hV => hV.1), ?_⟩
    apply Set.ext
    intro x
    constructor
    · rintro ⟨V, hV, hx⟩
      exact ⟨f ⁻¹' V, hV.2, hx⟩
    · rintro ⟨U, hU, hx⟩
      obtain ⟨V, hV, heq⟩ := h U hU
      refine ⟨V, ⟨hV, ?_⟩, ?_⟩
      · exact heq.symm ▸ hU
      · change x ∈ f ⁻¹' V
        rw [heq]
        exact hx

/-- The defining predicate of the final topology is the usual preimage test. -/
theorem isOpen_coinduced_iff (f : X → Y) (t : TopologicalSpace X) (U : Set Y) :
    @IsOpen Y (coinducedTopology f t) U ↔ t.IsOpen (f ⁻¹' U) := Iff.rfl

/-- The defining predicate of the initial topology is the usual preimage test. -/
theorem isOpen_induced_iff (f : X → Y) (t : TopologicalSpace Y) (U : Set X) :
    @IsOpen X (inducedTopology f t) U ↔ ∃ V, t.IsOpen V ∧ f ⁻¹' V = U := Iff.rfl

/-- The canonical map into its final topology is continuous. -/
theorem continuous_coinduced (f : X → Y) (t : TopologicalSpace X) :
    @Continuous X Y t (coinducedTopology f t) f :=
  @Continuous.mk X Y t (coinducedTopology f t) f (fun _ h => h)

/-- The canonical map out of its initial topology is continuous. -/
theorem continuous_induced (f : X → Y) (t : TopologicalSpace Y) :
    @Continuous X Y (inducedTopology f t) t f :=
  @Continuous.mk X Y (inducedTopology f t) t f (fun U hU => ⟨U, hU, rfl⟩)

/-- Characteristic property of the final topology; no surjectivity is needed. -/
theorem continuous_from_coinduced_iff (f : X → Y) (g : Y → Z)
    (tX : TopologicalSpace X) (tZ : TopologicalSpace Z) :
    @Continuous Y Z (coinducedTopology f tX) tZ g ↔
      @Continuous X Z tX tZ (g ∘ f) := by
  constructor
  · intro h
    exact @Continuous.mk X Z tX tZ (g ∘ f)
      (@Continuous.isOpen_preimage Y Z (coinducedTopology f tX) tZ g h)
  · intro h
    exact @Continuous.mk Y Z (coinducedTopology f tX) tZ g
      (@Continuous.isOpen_preimage X Z tX tZ (g ∘ f) h)

/-- Characteristic property of the initial topology. -/
theorem continuous_to_induced_iff (f : X → Y) (g : Z → X)
    (tY : TopologicalSpace Y) (tZ : TopologicalSpace Z) :
    @Continuous Z X tZ (inducedTopology f tY) g ↔
      @Continuous Z Y tZ tY (f ∘ g) := by
  constructor
  · intro h
    exact @Continuous.mk Z Y tZ tY (f ∘ g) (fun U hU =>
      @Continuous.isOpen_preimage Z X tZ (inducedTopology f tY) g h _ ⟨U, hU, rfl⟩)
  · intro h
    refine @Continuous.mk Z X tZ (inducedTopology f tY) g ?_
    rintro U ⟨V, hV, rfl⟩
    exact @Continuous.isOpen_preimage Z Y tZ tY (f ∘ g) h V hV

/-- Successive final topologies agree with the final topology of the composite. -/
theorem coinduced_comp (f : X → Y) (g : Y → Z) (t : TopologicalSpace X) :
    coinducedTopology g (coinducedTopology f t) = coinducedTopology (g ∘ f) t := by
  apply TopologicalSpace.ext
  funext U
  apply propext
  exact Iff.rfl

/-- Successive initial topologies agree with the initial topology of the composite. -/
theorem induced_comp (f : X → Y) (g : Y → Z) (t : TopologicalSpace Z) :
    inducedTopology f (inducedTopology g t) = inducedTopology (g ∘ f) t := by
  apply TopologicalSpace.ext
  funext U
  apply propext
  constructor
  · rintro ⟨V, ⟨W, hW, rfl⟩, hV⟩
    exact ⟨W, hW, hV⟩
  · rintro ⟨W, hW, hU⟩
    exact ⟨g ⁻¹' W, ⟨W, hW, rfl⟩, hU⟩

/-- The final topology along the identity is the original topology. -/
theorem coinduced_id (t : TopologicalSpace X) : coinducedTopology id t = t := by
  apply TopologicalSpace.ext
  funext U
  apply propext
  exact Iff.rfl

/-- The initial topology along the identity is the original topology. -/
theorem induced_id (t : TopologicalSpace X) : inducedTopology id t = t := by
  apply TopologicalSpace.ext
  funext U
  apply propext
  constructor
  · rintro ⟨V, hV, rfl⟩
    exact hV
  · intro hU
    exact ⟨U, hU, rfl⟩

/-- A topology is determined by continuity of the identity in both directions. -/
theorem topology_eq_of_continuous_id (t t' : TopologicalSpace X)
    (h : @Continuous X X t t' id) (h' : @Continuous X X t' t id) : t = t' := by
  apply TopologicalSpace.ext
  funext U
  apply propext
  constructor
  · intro hU
    exact @Continuous.isOpen_preimage X X t' t id h' U hU
  · intro hU
    exact @Continuous.isOpen_preimage X X t t' id h U hU

/-- The characteristic property determines the final topology uniquely.
Testing maps into arbitrary topologies on the same underlying set suffices.
Surjectivity of `q` is unnecessary for this stronger statement. -/
theorem coinducedTopology_unique (q : X → Y) (tX : TopologicalSpace X)
    (tY : TopologicalSpace Y)
    (h : ∀ (tZ : TopologicalSpace Y) (f : Y → Y),
      @Continuous Y Y tY tZ f ↔ @Continuous X Y tX tZ (f ∘ q)) :
    tY = coinducedTopology q tX := by
  apply topology_eq_of_continuous_id
  · exact (h (coinducedTopology q tX) id).2 (continuous_coinduced q tX)
  · apply (continuous_from_coinduced_iff q id tX tY).2
    exact (h tY id).1 (@Continuous.mk Y Y tY tY id (fun _ hU => hU))

/-- The characteristic property determines the initial topology uniquely.
Testing maps from arbitrary topologies on the same underlying set suffices. -/
theorem inducedTopology_unique (f : X → Y) (tX : TopologicalSpace X)
    (tY : TopologicalSpace Y)
    (h : ∀ (tZ : TopologicalSpace X) (g : X → X),
      @Continuous X X tZ tX g ↔ @Continuous X Y tZ tY (f ∘ g)) :
    tX = inducedTopology f tY := by
  apply topology_eq_of_continuous_id
  · apply (continuous_to_induced_iff f id tY tX).2
    exact (h tX id).1 (@Continuous.mk X X tX tX id (fun _ hU => hU))
  · exact (h (inducedTopology f tY) id).2 (continuous_induced f tY)

section OpenQuotientMaps

variable [tX : TopologicalSpace X] [tY : TopologicalSpace Y] [tZ : TopologicalSpace Z]

/-- A continuous surjective open map supplies the final topology on its target.
This uses Mathlib's native `IsOpenQuotientMap` predicate, which has no hidden
coinduced-topology field. -/
theorem openQuotient_topology_eq (q : X → Y) (hq : IsOpenQuotientMap q) :
    tY = coinducedTopology q tX := by
  apply TopologicalSpace.ext
  funext U
  apply propext
  constructor
  · intro hU
    exact hq.continuous.isOpen_preimage U hU
  · intro hU
    have H := hq.isOpenMap (q ⁻¹' U) hU
    have heq : q '' (q ⁻¹' U) = U := by
      apply Set.ext
      intro y
      constructor
      · rintro ⟨x, hx, rfl⟩
        exact hx
      · intro hy
        obtain ⟨x, rfl⟩ := hq.surjective y
        exact ⟨x, hy, rfl⟩
    exact heq ▸ H

/-- The characteristic property for a native continuous surjective open map. -/
theorem openQuotient_continuous_iff (q : X → Y) (hq : IsOpenQuotientMap q)
    (f : Y → Z) : Continuous f ↔ Continuous (f ∘ q) := by
  have htop := openQuotient_topology_eq q hq
  exact htop.symm ▸ continuous_from_coinduced_iff q f tX tZ

/-- Continuous surjective open maps are closed under composition. -/
theorem openQuotient_comp (q : X → Y) (p : Y → Z)
    (hq : IsOpenQuotientMap q) (hp : IsOpenQuotientMap p) :
    IsOpenQuotientMap (p ∘ q) where
  surjective := by
    intro z
    obtain ⟨y, rfl⟩ := hp.surjective z
    obtain ⟨x, rfl⟩ := hq.surjective y
    exact ⟨x, rfl⟩
  continuous := ⟨fun U hU =>
    hq.continuous.isOpen_preimage _ (hp.continuous.isOpen_preimage U hU)⟩
  isOpenMap := by
    intro U hU
    have H := hp.isOpenMap (q '' U) (hq.isOpenMap U hU)
    have heq : p '' (q '' U) = (p ∘ q) '' U := by
      apply Set.ext
      intro z
      constructor
      · rintro ⟨y, ⟨x, hx, rfl⟩, rfl⟩
        exact ⟨x, hx, rfl⟩
      · rintro ⟨x, hx, rfl⟩
        exact ⟨q x, ⟨x, hx, rfl⟩, rfl⟩
    exact heq ▸ H

end OpenQuotientMaps

end Lee.Topology.ChoiceFree
end -- Close the original anonymous public section.
end LeeChoiceFreePart02

/-! Part 3: Lee.Topology.ChoiceFreeQuotient
Source SHA256: 66d458eac9aecbfbce8de2bb7b281cdb4827569fc2e96f7c4075229b3a501572
-/
section LeeChoiceFreePart03






/-!
# Choice-free continuous descent on genuine quotients

The carrier is Lean's actual `Quot r`. Its topology is the usual final topology,
using `ChoiceFree.coinducedTopology` so that the union-axiom proof imports no
Choice. The instance is local to this file; Mathlib's global quotient topology
is not replaced. Every descended function is defined with `Quot.lift`, not by
selecting representatives. Arbitrary relations are allowed: `Quot r` identifies
the equivalence relation generated by `r`.

This proves the canonical-quotient form of Lee's characteristic, descent and
uniqueness results, and the functorial laws needed to transport geometric gluing.
The arbitrary-surjection presentation is deliberately not substituted for the
canonical quotient without accounting for the inverse map it would require.
-/

@[expose] public section

namespace Lee.Topology.ChoiceFree

universe u v w

variable {X : Type u} {Y : Type v} {Z : Type w}

/-- The actual quotient with its standard open-preimage topology. -/
@[instance_reducible]
def quotientTopology [tX : TopologicalSpace X] (r : X → X → Prop) :
    TopologicalSpace (Quot r) := coinducedTopology (Quot.mk r) tX

/-- Local instance used only by the declarations in this module. -/
local instance instQuotientTopology [TopologicalSpace X] (r : X → X → Prop) :
    TopologicalSpace (Quot r) := quotientTopology r

variable [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]

/-- A set in the quotient is open exactly when its inverse image is open. -/
theorem quotient_isOpen_iff (r : X → X → Prop) (U : Set (Quot r)) :
    IsOpen U ↔ IsOpen (Quot.mk r ⁻¹' U) := Iff.rfl

/-- The canonical continuous quotient projection. -/
def quotientProjection (r : X → X → Prop) : C(X, Quot r) :=
  ⟨Quot.mk r, continuous_coinduced (Quot.mk r) _⟩

@[simp]
theorem quotientProjection_apply (r : X → X → Prop) (x : X) :
    quotientProjection r x = Quot.mk r x := rfl

/-- Characteristic property of the quotient topology. -/
theorem quotient_continuous_iff (r : X → X → Prop) (f : Quot r → Y) :
    Continuous f ↔ Continuous (f ∘ Quot.mk r) :=
  continuous_from_coinduced_iff (Quot.mk r) f _ _

/-- Continuous descent, defined by quotient elimination. -/
def quotientLift (r : X → X → Prop) (f : C(X, Y))
    (hf : ∀ x x', r x x' → f x = f x') : C(Quot r, Y) where
  toFun := Quot.lift f hf
  continuous_toFun := (quotient_continuous_iff r _).2 f.continuous

@[simp]
theorem quotientLift_mk (r : X → X → Prop) (f : C(X, Y))
    (hf : ∀ x x', r x x' → f x = f x') (x : X) :
    quotientLift r f hf (Quot.mk r x) = f x := rfl

/-- Descent is unique among continuous maps with the prescribed values. -/
theorem quotientLift_unique (r : X → X → Prop) (f : C(X, Y))
    (hf : ∀ x x', r x x' → f x = f x') (g : C(Quot r, Y))
    (hg : ∀ x, g (Quot.mk r x) = f x) : g = quotientLift r f hf := by
  apply ContinuousMap.ext
  intro q
  induction q using Quot.ind with
  | _ x => exact hg x

/-- Existence and uniqueness of continuous descent; empty spaces are included. -/
theorem existsUnique_quotientLift (r : X → X → Prop) (f : C(X, Y))
    (hf : ∀ x x', r x x' → f x = f x') :
    ∃! g : C(Quot r, Y), ∀ x, g (Quot.mk r x) = f x :=
  ⟨quotientLift r f hf, fun _ => rfl, fun g hg => quotientLift_unique r f hf g hg⟩

/-- Unbundled descent, unique among all functions, with continuity proved. -/
theorem existsUnique_continuous_quotientLift (r : X → X → Prop) {f : X → Y}
    (hc : Continuous f) (hf : ∀ x x', r x x' → f x = f x') :
    ∃! g : Quot r → Y, Continuous g ∧ f = g ∘ Quot.mk r := by
  refine ⟨Quot.lift f hf, ⟨(quotient_continuous_iff r _).2 hc, rfl⟩, ?_⟩
  intro g hg
  funext q
  induction q using Quot.ind with
  | _ x => exact (congrFun hg.2 x).symm

/-- An equivalence expressing the full universal property on continuous maps. -/
def quotientLiftEquiv (r : X → X → Prop) :
    C(Quot r, Y) ≃ {f : C(X, Y) // ∀ x x', r x x' → f x = f x'} where
  toFun g := ⟨g.comp (quotientProjection r), fun x x' h => congrArg g (Quot.sound h)⟩
  invFun f := quotientLift r f.val f.property
  left_inv g := by
    apply ContinuousMap.ext
    intro q
    induction q using Quot.ind with
    | _ x => rfl
  right_inv f := by
    apply Subtype.ext
    apply ContinuousMap.ext
    intro x
    rfl

/-- Postcomposition commutes with continuous descent. -/
theorem quotientLift_postcomp (r : X → X → Prop) (f : C(X, Y))
    (hf : ∀ x x', r x x' → f x = f x') (g : C(Y, Z)) :
    g.comp (quotientLift r f hf) =
      quotientLift r (g.comp f) (fun x x' h => congrArg g (hf x x' h)) := by
  apply ContinuousMap.ext
  intro q
  induction q using Quot.ind with
  | _ x => rfl

/-- A continuous map inducing identifications descends to the actual quotients. -/
def quotientMap (r : X → X → Prop) (s : Y → Y → Prop) (f : C(X, Y))
    (hf : ∀ x x', r x x' → Quot.mk s (f x) = Quot.mk s (f x')) :
    C(Quot r, Quot s) :=
  quotientLift r ((quotientProjection s).comp f) hf

@[simp]
theorem quotientMap_mk (r : X → X → Prop) (s : Y → Y → Prop) (f : C(X, Y))
    (hf : ∀ x x', r x x' → Quot.mk s (f x) = Quot.mk s (f x')) (x : X) :
    quotientMap r s f hf (Quot.mk r x) = Quot.mk s (f x) := rfl

/-- Quotient transport sends identity maps to identity maps. -/
theorem quotientMap_id (r : X → X → Prop) :
    quotientMap r r (ContinuousMap.id X) (fun _ _ h => Quot.sound h) =
      ContinuousMap.id (Quot r) := by
  apply ContinuousMap.ext
  intro q
  induction q using Quot.ind with
  | _ x => rfl

/-- Quotient transport respects composition. The composite generator condition
is obtained by applying the second quotient map, without lifting a representative. -/
theorem quotientMap_comp (r : X → X → Prop) (s : Y → Y → Prop)
    (t : Z → Z → Prop) (f : C(X, Y)) (g : C(Y, Z))
    (hf : ∀ x x', r x x' → Quot.mk s (f x) = Quot.mk s (f x'))
    (hg : ∀ y y', s y y' → Quot.mk t (g y) = Quot.mk t (g y')) :
    (quotientMap s t g hg).comp (quotientMap r s f hf) =
      quotientMap r t (g.comp f)
        (fun x x' h => congrArg (quotientMap s t g hg) (hf x x' h)) := by
  apply ContinuousMap.ext
  intro q
  induction q using Quot.ind with
  | _ x => rfl

/-- Pulling a descended map back along a quotient transport is again descent. -/
theorem quotientLift_precomp (r : X → X → Prop) (s : Y → Y → Prop)
    (f : C(X, Y)) (g : C(Y, Z))
    (hf : ∀ x x', r x x' → Quot.mk s (f x) = Quot.mk s (f x'))
    (hg : ∀ y y', s y y' → g y = g y') :
    (quotientLift s g hg).comp (quotientMap r s f hf) =
      quotientLift r (g.comp f)
        (fun x x' h => congrArg (quotientLift s g hg) (hf x x' h)) := by
  apply ContinuousMap.ext
  intro q
  induction q using Quot.ind with
  | _ x => rfl

/-- Homeomorphic geometric gluing, assuming only compatibility on generators
in each direction. The inverse is an explicit second quotient elimination. -/
def quotientHomeomorph (r : X → X → Prop) (s : Y → Y → Prop) (e : X ≃ₜ Y)
    (hr : ∀ x x', r x x' → Quot.mk s (e x) = Quot.mk s (e x'))
    (hs : ∀ y y', s y y' → Quot.mk r (e.symm y) = Quot.mk r (e.symm y')) :
    Quot r ≃ₜ Quot s where
  toFun := quotientMap r s ⟨e, e.continuous⟩ hr
  invFun := quotientMap s r ⟨e.symm, e.symm.continuous⟩ hs
  left_inv := by
    intro q
    induction q using Quot.ind with
    | _ x => exact congrArg (Quot.mk r) (e.symm_apply_apply x)
  right_inv := by
    intro q
    induction q using Quot.ind with
    | _ y => exact congrArg (Quot.mk s) (e.apply_symm_apply y)
  continuous_toFun := (quotientMap r s ⟨e, e.continuous⟩ hr).continuous
  continuous_invFun := (quotientMap s r ⟨e.symm, e.symm.continuous⟩ hs).continuous

@[simp]
theorem quotientHomeomorph_mk (r : X → X → Prop) (s : Y → Y → Prop) (e : X ≃ₜ Y)
    (hr : ∀ x x', r x x' → Quot.mk s (e x) = Quot.mk s (e x'))
    (hs : ∀ y y', s y y' → Quot.mk r (e.symm y) = Quot.mk r (e.symm y')) (x : X) :
    quotientHomeomorph r s e hr hs (Quot.mk r x) = Quot.mk s (e x) := rfl

/-- Identifications are preserved and reflected by the transported gluing. -/
theorem quotientHomeomorph_identifications_iff (r : X → X → Prop)
    (s : Y → Y → Prop) (e : X ≃ₜ Y)
    (hr : ∀ x x', r x x' → Quot.mk s (e x) = Quot.mk s (e x'))
    (hs : ∀ y y', s y y' → Quot.mk r (e.symm y) = Quot.mk r (e.symm y'))
    (x x' : X) :
    Quot.mk r x = Quot.mk r x' ↔ Quot.mk s (e x) = Quot.mk s (e x') := by
  constructor
  · intro h
    exact congrArg (quotientHomeomorph r s e hr hs) h
  · intro h
    exact (quotientHomeomorph r s e hr hs).injective h

/-- The induced homeomorphism is the unique map commuting with projections. -/
theorem quotientHomeomorph_unique (r : X → X → Prop)
    (s : Y → Y → Prop) (e : X ≃ₜ Y)
    (hr : ∀ x x', r x x' → Quot.mk s (e x) = Quot.mk s (e x'))
    (hs : ∀ y y', s y y' → Quot.mk r (e.symm y) = Quot.mk r (e.symm y'))
    (h : Quot r ≃ₜ Quot s) (hh : ∀ x, h (Quot.mk r x) = Quot.mk s (e x)) :
    h = quotientHomeomorph r s e hr hs := by
  apply Homeomorph.ext
  intro q
  induction q using Quot.ind with
  | _ x => exact hh x

/-- Reversing the original homeomorphism reverses the induced homeomorphism. -/
theorem quotientHomeomorph_symm (r : X → X → Prop)
    (s : Y → Y → Prop) (e : X ≃ₜ Y)
    (hr : ∀ x x', r x x' → Quot.mk s (e x) = Quot.mk s (e x'))
    (hs : ∀ y y', s y y' → Quot.mk r (e.symm y) = Quot.mk r (e.symm y')) :
    (quotientHomeomorph r s e hr hs).symm = quotientHomeomorph s r e.symm hs hr := rfl

/-- A relation that identifies no distinct points has the original space as its
quotient, with the homeomorphism and inverse both explicitly constructed. -/
def quotientTrivialHomeomorph (r : X → X → Prop)
    (hr : ∀ x x', r x x' → x = x') : Quot r ≃ₜ X where
  toFun := quotientLift r (ContinuousMap.id X) hr
  invFun := Quot.mk r
  left_inv := by
    intro q
    induction q using Quot.ind with
    | _ x => rfl
  right_inv _ := rfl
  continuous_toFun := (quotientLift r (ContinuousMap.id X) hr).continuous
  continuous_invFun := (quotientProjection r).continuous

@[simp]
theorem quotientTrivialHomeomorph_mk (r : X → X → Prop)
    (hr : ∀ x x', r x x' → x = x') (x : X) :
    quotientTrivialHomeomorph r hr (Quot.mk r x) = x := rfl

/-- Canonical quotient spaces making the same identifications are homeomorphic.
This is the actual same-fiber hypothesis of Lee ITM 3.75, on `Quot` carriers. -/
def quotientHomeomorphOfSameIdentifications (r s : X → X → Prop)
    (h : ∀ x x', Quot.mk r x = Quot.mk r x' ↔ Quot.mk s x = Quot.mk s x') :
    Quot r ≃ₜ Quot s :=
  quotientHomeomorph r s (Homeomorph.refl X)
    (fun x x' hr => (h x x').1 (Quot.sound hr))
    (fun x x' hs => (h x x').2 (Quot.sound hs))

@[simp]
theorem quotientHomeomorphOfSameIdentifications_mk (r s : X → X → Prop)
    (h : ∀ x x', Quot.mk r x = Quot.mk r x' ↔ Quot.mk s x = Quot.mk s x') (x : X) :
    quotientHomeomorphOfSameIdentifications r s h (Quot.mk r x) = Quot.mk s x := rfl

/-- The commuting homeomorphism of canonical quotient spaces exists uniquely. -/
theorem existsUnique_quotientHomeomorphOfSameIdentifications (r s : X → X → Prop)
    (h : ∀ x x', Quot.mk r x = Quot.mk r x' ↔ Quot.mk s x = Quot.mk s x') :
    ∃! e : Quot r ≃ₜ Quot s, ∀ x, e (Quot.mk r x) = Quot.mk s x := by
  refine ⟨quotientHomeomorphOfSameIdentifications r s h, fun _ => rfl, ?_⟩
  intro e he
  apply Homeomorph.ext
  intro q
  induction q using Quot.ind with
  | _ x => exact he x

end Lee.Topology.ChoiceFree
end -- Close the original anonymous public section.
end LeeChoiceFreePart03

/-! Part 4: Lee.Topology.ChoiceFreeSubspace
Source SHA256: 7259e0b7ff900e5a9de1e9ff7cab3eb4307fb05595aa4a31bd17f629f2943bbd
-/
section LeeChoiceFreePart04






/-!
# Choice-free subspaces and continuous restrictions

The carrier is the usual subtype of a set. Its topology is the usual initial
topology along the inclusion, built with the Choice-free union proof. The instance
is local, so Mathlib's global subtype topology is not modified.

These are the actual subspace characteristic property, inclusion, restriction
and topology uniqueness statements (Lee ITM 3.8--3.10, 3.24), together with a
homeomorphism comparing nested subtypes (3.11(a)) and transport under a given
ambient homeomorphism. No separation or countability hypotheses are needed.
-/

@[expose] public section

namespace Lee.Topology.ChoiceFree

open Set

universe u v w

variable {X : Type u} {Y : Type v} {Z : Type w}

/-- The usual subspace topology, with Choice-free proof fields. -/
@[instance_reducible]
def subspaceTopology [tX : TopologicalSpace X] (S : Set X) : TopologicalSpace S :=
  inducedTopology Subtype.val tX

/-- Local instance used only by the declarations in this module. -/
local instance instSubspaceTopology [TopologicalSpace X] (S : Set X) :
    TopologicalSpace S := subspaceTopology S

variable [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]

/-- The open subsets of a subspace are exactly ambient open preimages. -/
theorem subspace_isOpen_iff (S : Set X) (U : Set S) :
    IsOpen U ↔ ∃ V : Set X, IsOpen V ∧ Subtype.val ⁻¹' V = U := Iff.rfl

/-- The continuous inclusion of a subspace into its ambient space. -/
def subspaceInclusion (S : Set X) : C(S, X) :=
  ⟨Subtype.val, continuous_induced Subtype.val _⟩

@[simp]
theorem subspaceInclusion_apply (S : Set X) (x : S) :
    subspaceInclusion S x = x.val := rfl

/-- The characteristic property of the subspace topology. -/
theorem subspace_continuous_iff (S : Set X) (f : Y → S) :
    Continuous f ↔ Continuous (Subtype.val ∘ f) :=
  continuous_to_induced_iff Subtype.val f _ _

/-- Restricting the domain of a continuous map preserves continuity. -/
def restrictDomain (f : C(X, Y)) (S : Set X) : C(S, Y) :=
  f.comp (subspaceInclusion S)

@[simp]
theorem restrictDomain_apply (f : C(X, Y)) (S : Set X) (x : S) :
    restrictDomain f S x = f x.val := rfl

/-- Restricting the codomain of a continuous map to any set containing its image. -/
def restrictCodomain (f : C(X, Y)) (T : Set Y) (h : ∀ x, f x ∈ T) : C(X, T) :=
  ⟨fun x => ⟨f x, h x⟩, (subspace_continuous_iff T _).2 f.continuous⟩

@[simp]
theorem restrictCodomain_apply_val (f : C(X, Y)) (T : Set Y)
    (h : ∀ x, f x ∈ T) (x : X) : (restrictCodomain f T h x).val = f x := rfl

/-- Expanding the codomain from a subspace to the ambient space preserves continuity. -/
theorem continuous_expandCodomain (T : Set Y) (f : C(X, T)) :
    Continuous (Subtype.val ∘ f) := (subspace_continuous_iff T f).1 f.continuous

/-- The restricted codomain map composes with inclusion to recover the original. -/
theorem inclusion_comp_restrictCodomain (f : C(X, Y)) (T : Set Y)
    (h : ∀ x, f x ∈ T) :
    (subspaceInclusion T).comp (restrictCodomain f T h) = f := by
  apply ContinuousMap.ext
  intro x
  rfl

/-- The subspace topology is uniquely determined by its characteristic property. -/
theorem subspaceTopology_unique (S : Set X) (tS : TopologicalSpace S)
    (h : ∀ (tZ : TopologicalSpace S) (f : S → S),
      @Continuous S S tZ tS f ↔ @Continuous S X tZ _ (Subtype.val ∘ f)) :
    tS = subspaceTopology S := inducedTopology_unique Subtype.val tS _ h

/-- Nested subspaces carry the same topology as the original ambient subspace,
with the harmless nesting of subtype carriers removed by an explicit map. -/
def nestedSubspaceHomeomorph (R S : Set X) (hRS : R ⊆ S) :
    @Homeomorph {x : S // x.val ∈ R} R
      (@subspaceTopology S (subspaceTopology S) {x : S | x.val ∈ R})
      (subspaceTopology R) where
  toFun x := ⟨x.val.val, x.property⟩
  invFun x := ⟨⟨x.val, hRS x.property⟩, x.property⟩
  left_inv _ := rfl
  right_inv _ := rfl
  continuous_toFun := by
    let : TopologicalSpace S := subspaceTopology S
    let : TopologicalSpace {x : S // x.val ∈ R} := subspaceTopology {x : S | x.val ∈ R}
    apply (subspace_continuous_iff R _).2
    exact ((subspaceInclusion S).comp
      (subspaceInclusion {x : S | x.val ∈ R})).continuous
  continuous_invFun := by
    let : TopologicalSpace S := subspaceTopology S
    let : TopologicalSpace {x : S // x.val ∈ R} := subspaceTopology {x : S | x.val ∈ R}
    apply (subspace_continuous_iff {x : S | x.val ∈ R} _).2
    apply (subspace_continuous_iff S _).2
    exact (subspaceInclusion R).continuous

@[simp]
theorem nestedSubspaceHomeomorph_apply_val (R S : Set X) (hRS : R ⊆ S)
    (x : {x : S // x.val ∈ R}) :
    (nestedSubspaceHomeomorph R S hRS x).val = x.val.val := rfl

/-- Ambient homeomorphisms restrict to corresponding subspaces, by explicit maps. -/
def subspaceHomeomorph (e : X ≃ₜ Y) (S : Set X) (T : Set Y)
    (h : ∀ x, x ∈ S ↔ e x ∈ T) : S ≃ₜ T where
  toFun x := ⟨e x.val, (h x.val).1 x.property⟩
  invFun y := ⟨e.symm y.val, (h (e.symm y.val)).2 (by
    rw [e.apply_symm_apply]
    exact y.property)⟩
  left_inv x := Subtype.ext (e.symm_apply_apply x.val)
  right_inv y := Subtype.ext (e.apply_symm_apply y.val)
  continuous_toFun := by
    apply (subspace_continuous_iff T _).2
    exact e.continuous.comp (subspaceInclusion S).continuous
  continuous_invFun := by
    apply (subspace_continuous_iff S _).2
    exact e.symm.continuous.comp (subspaceInclusion T).continuous

@[simp]
theorem subspaceHomeomorph_apply_val (e : X ≃ₜ Y) (S : Set X) (T : Set Y)
    (h : ∀ x, x ∈ S ↔ e x ∈ T) (x : S) :
    (subspaceHomeomorph e S T h x).val = e x.val := rfl

/-- Inclusion of an open subspace is an open map. -/
theorem isOpenMap_subspaceInclusion (S : Set X) (hS : IsOpen S) :
    IsOpenMap (subspaceInclusion S) := by
  intro U hU
  obtain ⟨V, hV, rfl⟩ := hU
  have heq : subspaceInclusion S '' (Subtype.val ⁻¹' V) = S ∩ V := by
    apply Set.ext
    intro x
    constructor
    · rintro ⟨y, hy, rfl⟩
      exact ⟨y.property, hy⟩
    · rintro ⟨hxS, hxV⟩
      exact ⟨⟨x, hxS⟩, hxV, rfl⟩
  rw [heq]
  exact hS.inter hV

/-- Continuity can be checked on any open cover, without choosing a cover
member at each point. This is the continuity step in the open-cover gluing lemma;
it assumes the global function is already given and does not silently choose
values from merely propositional gluing data. -/
theorem continuous_iff_on_open_cover {ι : Type*} (S : ι → Set X)
    (hS : ∀ i, IsOpen (S i)) (hcover : ∀ x, ∃ i, x ∈ S i) (f : X → Y) :
    Continuous f ↔ ∀ i, Continuous (fun x : S i => f x.val) := by
  constructor
  · intro hf i
    exact hf.comp (subspaceInclusion (S i)).continuous
  · intro hf
    refine ⟨?_⟩
    intro U hU
    let T : Set (Set X) := {V | ∃ i, V = subspaceInclusion (S i) ''
      ((fun x : S i => f x.val) ⁻¹' U)}
    have hT : IsOpen (⋃₀ T) := isOpen_sUnion (by
      intro V hV
      obtain ⟨i, rfl⟩ := hV
      exact isOpenMap_subspaceInclusion (S i) (hS i) _ ((hf i).isOpen_preimage U hU))
    have heq : ⋃₀ T = f ⁻¹' U := by
      apply Set.ext
      intro x
      constructor
      · rintro ⟨V, ⟨i, rfl⟩, ⟨y, hy, rfl⟩⟩
        exact hy
      · intro hx
        obtain ⟨i, hi⟩ := hcover x
        exact ⟨_, ⟨i, rfl⟩, ⟨⟨x, hi⟩, hx, rfl⟩⟩
    exact heq ▸ hT

/-- Lee's local criterion for continuity, with existential neighbourhoods and
no selection of a neighbourhood for each point. -/
theorem continuous_iff_locally (f : X → Y) :
    Continuous f ↔ ∀ x, ∃ S : Set X,
      IsOpen S ∧ x ∈ S ∧ Continuous (fun y : S => f y.val) := by
  constructor
  · intro hf x
    exact ⟨Set.univ, isOpen_univ, Set.mem_univ x,
      hf.comp (subspaceInclusion Set.univ).continuous⟩
  · intro hf
    let ι := {S : Set X // IsOpen S ∧ Continuous (fun y : S => f y.val)}
    let S : ι → Set X := Subtype.val
    have hcover : ∀ x, ∃ i : ι, x ∈ S i := by
      intro x
      obtain ⟨U, hU, hx, hc⟩ := hf x
      exact ⟨⟨U, hU, hc⟩, hx⟩
    exact (continuous_iff_on_open_cover S (fun i => i.property.1) hcover f).2
      (fun i => i.property.2)

end Lee.Topology.ChoiceFree
end -- Close the original anonymous public section.
end LeeChoiceFreePart04

/-! Part 5: Lee.LinearAlgebra.ChoiceFreeProjection
Source SHA256: 54683719158cad42ce5d262f955132640e2c3602913acf780c513952759228c7
-/
section LeeChoiceFreePart05




/-!
# Explicit decompositions supplied by an idempotent linear map

The image below is the actual existential image, packaged directly as a native
`Submodule`.  No preimage, basis, or complementary subspace is selected.  The
projection itself computes the image coordinate, and subtraction computes the
kernel coordinate.  This gives an actual `LinearEquiv`, not merely a bijectivity
assertion or a certificate containing the conclusion.

The generic construction works for modules over an arbitrary ring, without
finite-dimensionality.  Its intended transitive axiom policy excludes
`Classical.choice` in definitions, statements, proofs, and generated helpers.
-/

@[expose] public section

set_option autoImplicit false

namespace Lee.ChoiceFree.Projection

variable {R V W : Type*} [Ring R] [AddCommGroup V] [Module R V]
  [AddCommGroup W] [Module R W]

/-- Additivity and preservation of negation prove subtraction directly. -/
theorem map_sub (A : V →ₗ[R] W) (x y : V) : A (x - y) = A x - A y := by
  rw [sub_eq_add_neg, A.map_add, A.map_neg, sub_eq_add_neg]

/-- The literal image as a native submodule, with closure proved from witnesses. -/
def image (A : V →ₗ[R] W) : Submodule R W where
  carrier := {y | ∃ x, A x = y}
  zero_mem' := ⟨0, A.map_zero⟩
  add_mem' := by
    rintro y z ⟨x, rfl⟩ ⟨w, rfl⟩
    exact ⟨x + w, A.map_add x w⟩
  smul_mem' := by
    rintro c y ⟨x, rfl⟩
    exact ⟨c • x, A.map_smul c x⟩

@[simp] theorem mem_image (A : V →ₗ[R] W) (y : W) :
    y ∈ image A ↔ ∃ x, A x = y := Iff.rfl

/-- The complement operator is given pointwise, without an ambient endomorphism-ring instance. -/
def complement (P : V →ₗ[R] V) : V →ₗ[R] V where
  toFun x := x - P x
  map_add' x y := by
    rw [map_add]
    exact add_sub_add_comm x y (P x) (P y)
  map_smul' c x := by
    change c • x - P (c • x) = c • (x - P x)
    rw [map_smul, smul_sub]

@[simp] theorem complement_apply (P : V →ₗ[R] V) (x : V) :
    complement P x = x - P x := rfl

theorem projection_add_complement (P : V →ₗ[R] V) (x : V) :
    P x + complement P x = x := add_sub_cancel _ _

variable (P : V →ₗ[R] V) (hP : ∀ x, P (P x) = P x)

include hP

theorem image_iff_fixed (x : V) : x ∈ image P ↔ P x = x := by
  constructor
  · rintro ⟨y, rfl⟩
    exact hP y
  · intro hx
    exact ⟨x, hx⟩

theorem complement_mem_kernel (x : V) : complement P x ∈ LinearMap.ker P := by
  change P (x - P x) = 0
  rw [map_sub, hP x, sub_self]

omit hP in
theorem complement_fixed_of_kernel {x : V} (hx : x ∈ LinearMap.ker P) :
    complement P x = x := by
  change x - P x = x
  change P x = 0 at hx
  rw [hx, sub_zero]

theorem complement_zero_of_image {x : V} (hx : x ∈ image P) :
    complement P x = 0 := by
  change x - P x = 0
  rw [(image_iff_fixed P hP x).mp hx, sub_self]

theorem complement_idempotent : ∀ x, complement P (complement P x) = complement P x := by
  intro x
  exact complement_fixed_of_kernel P (complement_mem_kernel P hP x)

theorem kernel_complement_iff_image (x : V) :
    x ∈ LinearMap.ker (complement P) ↔ x ∈ image P := by
  constructor
  · intro hx
    apply (image_iff_fixed P hP x).mpr
    change x - P x = 0 at hx
    exact (sub_eq_zero.mp hx).symm
  · exact complement_zero_of_image P hP

theorem image_complement_iff_kernel (x : V) :
    x ∈ image (complement P) ↔ x ∈ LinearMap.ker P := by
  constructor
  · rintro ⟨y, rfl⟩
    exact complement_mem_kernel P hP y
  · intro hx
    exact ⟨x, complement_fixed_of_kernel P hx⟩

theorem image_inter_kernel_eq_zero {x : V}
    (hi : x ∈ image P) (hk : x ∈ LinearMap.ker P) : x = 0 := by
  exact ((image_iff_fixed P hP x).mp hi).symm.trans hk

/-- The image/kernel coordinates are computed by `P x` and `x - P x`. -/
def decomposition : V ≃ₗ[R] image P × LinearMap.ker P where
  toFun x := (⟨P x, x, rfl⟩, ⟨complement P x, complement_mem_kernel P hP x⟩)
  invFun y := (y.1 : V) + (y.2 : V)
  left_inv := projection_add_complement P
  right_inv y := by
    apply Prod.ext
    · apply Subtype.ext
      change P ((y.1 : V) + (y.2 : V)) = y.1
      rw [map_add, (image_iff_fixed P hP _).mp y.1.property,
        show P (y.2 : V) = 0 from y.2.property, add_zero]
    · apply Subtype.ext
      change complement P ((y.1 : V) + (y.2 : V)) = y.2
      rw [(complement P).map_add, complement_zero_of_image P hP y.1.property,
        complement_fixed_of_kernel P y.2.property, zero_add]
  map_add' x y := by
    apply Prod.ext <;> apply Subtype.ext
    · exact P.map_add x y
    · exact (complement P).map_add x y
  map_smul' c x := by
    apply Prod.ext <;> apply Subtype.ext
    · exact P.map_smul c x
    · exact (complement P).map_smul c x

@[simp] theorem decomposition_fst (x : V) :
    ((decomposition P hP x).1 : V) = P x := rfl

@[simp] theorem decomposition_snd (x : V) :
    ((decomposition P hP x).2 : V) = x - P x := rfl

@[simp] theorem decomposition_symm (x : image P × LinearMap.ker P) :
    (decomposition P hP).symm x = (x.1 : V) + (x.2 : V) := rfl

/-- Every vector has exactly one decomposition with these actual subspaces. -/
theorem existsUnique_decomposition (x : V) :
    ∃! y : image P × LinearMap.ker P, (y.1 : V) + (y.2 : V) = x := by
  refine ⟨decomposition P hP x, (decomposition P hP).left_inv x, ?_⟩
  intro y hy
  apply (decomposition P hP).symm.injective
  exact hy.trans ((decomposition P hP).left_inv x).symm

/-- The projection is uniquely determined by its image and its kernel. -/
theorem eq_of_image_eq_of_kernel_eq (Q : V →ₗ[R] V)
    (hQ : ∀ x, Q (Q x) = Q x)
    (hi : image P = image Q) (hk : LinearMap.ker P = LinearMap.ker Q) : P = Q := by
  apply LinearMap.ext
  intro x
  have hpx : P x ∈ image Q := hi ▸ (show P x ∈ image P from ⟨x, rfl⟩)
  have hrx : complement P x ∈ LinearMap.ker Q := hk ▸ complement_mem_kernel P hP x
  have hx := congrArg Q (projection_add_complement P x)
  rw [map_add, (image_iff_fixed Q hQ _).mp hpx,
    show Q (complement P x) = 0 from hrx, add_zero] at hx
  exact hx

omit hP

/-- A map intertwining two projections restricts to their actual images. -/
def imageMap (Q : W →ₗ[R] W) (A : V →ₗ[R] W)
    (hA : ∀ x, A (P x) = Q (A x)) : image P →ₗ[R] image Q where
  toFun x := ⟨A x, by
    rcases x.property with ⟨y, hy⟩
    exact ⟨A y, (hA y).symm.trans (congrArg A hy)⟩⟩
  map_add' x y := Subtype.ext (A.map_add x y)
  map_smul' c x := Subtype.ext (A.map_smul c x)

/-- The same intertwiner restricts to the kernels. -/
def kernelMap (Q : W →ₗ[R] W) (A : V →ₗ[R] W)
    (hA : ∀ x, A (P x) = Q (A x)) : LinearMap.ker P →ₗ[R] LinearMap.ker Q where
  toFun x := ⟨A x, by
    change Q (A x) = 0
    rw [← hA, show P (x : V) = 0 from x.property, A.map_zero]⟩
  map_add' x y := Subtype.ext (A.map_add x y)
  map_smul' c x := Subtype.ext (A.map_smul c x)

include hP

/-- Explicit image/kernel decomposition is natural for every intertwiner. -/
theorem decomposition_natural (Q : W →ₗ[R] W) (hQ : ∀ x, Q (Q x) = Q x)
    (A : V →ₗ[R] W) (hA : ∀ x, A (P x) = Q (A x)) (x : V) :
    decomposition Q hQ (A x) =
      (imageMap P Q A hA (decomposition P hP x).1,
        kernelMap P Q A hA (decomposition P hP x).2) := by
  apply Prod.ext <;> apply Subtype.ext
  · exact (hA x).symm
  · change A x - Q (A x) = A (x - P x)
    rw [map_sub, hA]

end Lee.ChoiceFree.Projection
end -- Close the original anonymous public section.
end LeeChoiceFreePart05

/-! Part 6: Lee.LinearAlgebra.ChoiceFreeInvolution
Source SHA256: 03c2b6d52b2468a2e07bee4f15e65b9116c4149c945cf3f772705883ebf35f65
-/
section LeeChoiceFreePart06







/-!
# Choice-free eigenspace decomposition of a linear involution

All scalar inverses are taken from the inverse operation supplied in `Field`.
The longer default route through `DivisionCommMonoid` proves extra algebraic
laws classically; selecting the direct projection avoids that dependency while
leaving the operation, hypotheses, and mathematical construction unchanged.

The eigenspaces are native `Submodule`s and the decomposition is a native
`LinearEquiv` with an explicit inverse.  No finite-dimensionality, basis,
diagonalization theorem, or selection of eigenvectors is used.
-/

@[expose] public section

set_option autoImplicit false

namespace Lee.ChoiceFree.Involution

variable {R V W : Type*} [Field R]
  [AddCommGroup V] [Module R V] [AddCommGroup W] [Module R W]

/-- Use the inverse already contained in the given field structure. -/
local instance directInv : Inv R := DivisionRing.toDivInvMonoid.toInv

/-- The fixed-point submodule. -/
def fixed (s : V →ₗ[R] V) : Submodule R V where
  carrier := {x | s x = x}
  zero_mem' := s.map_zero
  add_mem' := by
    intro x y hx hy
    change s (x + y) = x + y
    rw [map_add, hx, hy]
  smul_mem' := by
    intro c x hx
    change s (c • x) = c • x
    rw [map_smul, hx]

/-- The minus-one eigenspace, constructed without selecting eigenvectors. -/
def antiFixed (s : V →ₗ[R] V) : Submodule R V where
  carrier := {x | s x = -x}
  zero_mem' := by
    change s 0 = -0
    rw [map_zero, neg_zero]
  add_mem' := by
    intro x y hx hy
    change s (x + y) = -(x + y)
    rw [map_add, hx, hy, neg_add]
  smul_mem' := by
    intro c x hx
    change s (c • x) = -(c • x)
    rw [map_smul, hx, smul_neg]

@[simp] theorem mem_fixed (s : V →ₗ[R] V) (x : V) :
    x ∈ fixed s ↔ s x = x := Iff.rfl

@[simp] theorem mem_antiFixed (s : V →ₗ[R] V) (x : V) :
    x ∈ antiFixed s ↔ s x = -x := Iff.rfl

/-- The actual plus projection, specified pointwise. -/
def plus (s : V →ₗ[R] V) : V →ₗ[R] V where
  toFun x := (2 : R)⁻¹ • (x + s x)
  map_add' x y := by rw [map_add, add_add_add_comm, smul_add]
  map_smul' c x := by
    change (2 : R)⁻¹ • (c • x + s (c • x)) = c • ((2 : R)⁻¹ • (x + s x))
    rw [map_smul, ← smul_add, smul_comm]

/-- The actual minus projection, specified pointwise. -/
def minus (s : V →ₗ[R] V) : V →ₗ[R] V where
  toFun x := (2 : R)⁻¹ • (x - s x)
  map_add' x y := by rw [map_add, add_sub_add_comm, smul_add]
  map_smul' c x := by
    change (2 : R)⁻¹ • (c • x - s (c • x)) = c • ((2 : R)⁻¹ • (x - s x))
    rw [map_smul, ← smul_sub, smul_comm]

@[simp] theorem plus_apply (s : V →ₗ[R] V) (x : V) :
    plus s x = (2 : R)⁻¹ • (x + s x) := rfl

@[simp] theorem minus_apply (s : V →ₗ[R] V) (x : V) :
    minus s x = (2 : R)⁻¹ • (x - s x) := rfl

variable [CharZero R]

theorem half_double (x : V) : (2 : R)⁻¹ • (x + x) = x := by
  rw [← two_smul R x, ← mul_smul,
    inv_mul_cancel₀ (two_ne_zero : (2 : R) ≠ 0), one_smul]

theorem plus_add_minus (s : V →ₗ[R] V) (x : V) : plus s x + minus s x = x := by
  rw [plus_apply, minus_apply, ← smul_add]
  have h : (x + s x) + (x - s x) = x + x := by abel
  rw [h, half_double]

theorem plus_sub_minus (s : V →ₗ[R] V) (x : V) : plus s x - minus s x = s x := by
  rw [plus_apply, minus_apply, ← smul_sub]
  have h : (x + s x) - (x - s x) = s x + s x := by abel
  rw [h, half_double]

theorem plus_fixed (s : V →ₗ[R] V) {x : V} (hx : x ∈ fixed s) : plus s x = x := by
  change s x = x at hx
  rw [plus_apply, hx, half_double]

omit [CharZero R] in
theorem minus_fixed (s : V →ₗ[R] V) {x : V} (hx : x ∈ fixed s) : minus s x = 0 := by
  change s x = x at hx
  rw [minus_apply, hx, sub_self, smul_zero]

omit [CharZero R] in
theorem plus_antiFixed (s : V →ₗ[R] V) {x : V} (hx : x ∈ antiFixed s) : plus s x = 0 := by
  change s x = -x at hx
  rw [plus_apply, hx, add_neg_cancel, smul_zero]

theorem minus_antiFixed (s : V →ₗ[R] V) {x : V} (hx : x ∈ antiFixed s) : minus s x = x := by
  change s x = -x at hx
  rw [minus_apply, hx, sub_neg_eq_add, half_double]

theorem fixed_inter_antiFixed {s : V →ₗ[R] V} {x : V}
    (hx : x ∈ fixed s) (hy : x ∈ antiFixed s) : x = 0 := by
  exact (plus_fixed s hx).symm.trans (plus_antiFixed s hy)

variable (s : V →ₗ[R] V) (hs : Function.Involutive s)

include hs

omit [CharZero R] in
theorem plus_mem (x : V) : plus s x ∈ fixed s := by
  change s ((2 : R)⁻¹ • (x + s x)) = (2 : R)⁻¹ • (x + s x)
  rw [map_smul, map_add, hs x, add_comm (s x) x]

omit [CharZero R] in
theorem minus_mem (x : V) : minus s x ∈ antiFixed s := by
  change s ((2 : R)⁻¹ • (x - s x)) = -((2 : R)⁻¹ • (x - s x))
  rw [map_smul, Projection.map_sub, hs x, ← smul_neg, neg_sub]

theorem plus_idempotent (x : V) : plus s (plus s x) = plus s x :=
  plus_fixed s (plus_mem s hs x)

theorem minus_idempotent (x : V) : minus s (minus s x) = minus s x :=
  minus_antiFixed s (minus_mem s hs x)

omit [CharZero R] in
theorem plus_minus (x : V) : plus s (minus s x) = 0 :=
  plus_antiFixed s (minus_mem s hs x)

omit [CharZero R] in
theorem minus_plus (x : V) : minus s (plus s x) = 0 :=
  minus_fixed s (plus_mem s hs x)

theorem image_plus_iff (x : V) : x ∈ Projection.image (plus s) ↔ x ∈ fixed s := by
  constructor
  · rintro ⟨y, rfl⟩
    exact plus_mem s hs y
  · intro hx
    exact ⟨x, plus_fixed s hx⟩

theorem image_minus_iff (x : V) : x ∈ Projection.image (minus s) ↔ x ∈ antiFixed s := by
  constructor
  · rintro ⟨y, rfl⟩
    exact minus_mem s hs y
  · intro hx
    exact ⟨x, minus_antiFixed s hx⟩

theorem kernel_plus_iff (x : V) : x ∈ LinearMap.ker (plus s) ↔ x ∈ antiFixed s := by
  constructor
  · intro hx
    change plus s x = 0 at hx
    have h : minus s x = x := by
      have he := plus_add_minus s x
      rw [hx, zero_add] at he
      exact he
    exact h ▸ minus_mem s hs x
  · exact plus_antiFixed s

theorem kernel_minus_iff (x : V) : x ∈ LinearMap.ker (minus s) ↔ x ∈ fixed s := by
  constructor
  · intro hx
    change minus s x = 0 at hx
    have h : plus s x = x := by
      have he := plus_add_minus s x
      rw [hx, add_zero] at he
      exact he
    exact h ▸ plus_mem s hs x
  · exact minus_fixed s

/-- Explicit eigenspace isomorphism: the inverse adds the two vectors. -/
def decomposition : V ≃ₗ[R] fixed s × antiFixed s where
  toFun x := (⟨plus s x, plus_mem s hs x⟩, ⟨minus s x, minus_mem s hs x⟩)
  invFun x := (x.1 : V) + (x.2 : V)
  left_inv := plus_add_minus s
  right_inv x := by
    apply Prod.ext <;> apply Subtype.ext
    · change plus s ((x.1 : V) + (x.2 : V)) = x.1
      rw [(plus s).map_add, plus_fixed s x.1.property, plus_antiFixed s x.2.property, add_zero]
    · change minus s ((x.1 : V) + (x.2 : V)) = x.2
      rw [(minus s).map_add, minus_fixed s x.1.property, minus_antiFixed s x.2.property, zero_add]
  map_add' x y := by
    apply Prod.ext <;> apply Subtype.ext
    · exact (plus s).map_add x y
    · exact (minus s).map_add x y
  map_smul' c x := by
    apply Prod.ext <;> apply Subtype.ext
    · exact (plus s).map_smul c x
    · exact (minus s).map_smul c x

@[simp] theorem decomposition_fst (x : V) : ((decomposition s hs x).1 : V) = plus s x := rfl

@[simp] theorem decomposition_snd (x : V) : ((decomposition s hs x).2 : V) = minus s x := rfl

@[simp] theorem decomposition_symm (x : fixed s × antiFixed s) :
    (decomposition s hs).symm x = (x.1 : V) + (x.2 : V) := rfl

theorem existsUnique_decomposition (x : V) :
    ∃! y : fixed s × antiFixed s, (y.1 : V) + (y.2 : V) = x := by
  refine ⟨decomposition s hs x, plus_add_minus s x, ?_⟩
  intro y hy
  apply (decomposition s hs).symm.injective
  exact hy.trans (plus_add_minus s x).symm

omit hs [CharZero R] in
/-- Intertwining maps commute with the explicit plus projections. -/
theorem map_plus (t : W →ₗ[R] W) (A : V →ₗ[R] W)
    (hA : ∀ x, A (s x) = t (A x)) (x : V) : A (plus s x) = plus t (A x) := by
  rw [plus_apply, map_smul, map_add, hA, plus_apply]

omit hs [CharZero R] in
/-- Intertwining maps commute with the explicit minus projections. -/
theorem map_minus (t : W →ₗ[R] W) (A : V →ₗ[R] W)
    (hA : ∀ x, A (s x) = t (A x)) (x : V) : A (minus s x) = minus t (A x) := by
  rw [minus_apply, map_smul, Projection.map_sub, hA, minus_apply]

end Lee.ChoiceFree.Involution
end -- Close the original anonymous public section.
end LeeChoiceFreePart06

/-! Part 7: Lee.LinearAlgebra.ChoiceFreeLinearMaps
Source SHA256: 2b152f44a15e7057759440fdd86b0b260a15b2cf8a5bd5cb7d21d25bcb4d798d
-/
section LeeChoiceFreePart07




/-!
# Lee's elementary linear-map exercises without Choice

This module covers Introduction to Smooth Manifolds, Appendix B, Exercise
B.14(a), (b), (d), (e), and (f): kernels and images, the injectivity criterion,
composition, cancellation consequences, and explicit counterexamples to the
invalid reverse consequences.  All results hold for modules over a ring.
The dimension assertion in part (c) is not claimed here.
-/

@[expose] public section

set_option autoImplicit false

namespace Lee.ChoiceFree.LinearMaps

variable {R U V W : Type*} [Ring R]
  [AddCommGroup U] [Module R U] [AddCommGroup V] [Module R V]
  [AddCommGroup W] [Module R W]

/-- Exercise B.14(a): the actual kernel is closed under addition. -/
theorem kernel_add (A : U →ₗ[R] V) {x y : U}
    (hx : x ∈ LinearMap.ker A) (hy : y ∈ LinearMap.ker A) :
    x + y ∈ LinearMap.ker A := by
  change A x = 0 at hx
  change A y = 0 at hy
  change A (x + y) = 0
  rw [A.map_add, hx, hy, zero_add]

/-- Exercise B.14(a): the actual kernel is closed under scalar multiplication. -/
theorem kernel_smul (A : U →ₗ[R] V) (c : R) {x : U}
    (hx : x ∈ LinearMap.ker A) : c • x ∈ LinearMap.ker A := by
  change A x = 0 at hx
  change A (c • x) = 0
  rw [A.map_smul, hx, smul_zero]

/-- Exercise B.14(b), with the native kernel and zero submodule. -/
theorem injective_iff_kernel_eq_bot (A : U →ₗ[R] V) :
    Function.Injective A ↔ LinearMap.ker A = ⊥ := by
  constructor
  · intro hA
    apply Submodule.ext
    intro x
    constructor
    · intro hx
      apply (Submodule.mem_bot R).mpr
      apply hA
      exact hx.trans A.map_zero.symm
    · intro hx
      have h := (Submodule.mem_bot R).mp hx
      exact h ▸ A.map_zero
  · intro hk x y hxy
    have h : x - y ∈ LinearMap.ker A := by
      change A (x - y) = 0
      rw [Projection.map_sub, hxy, sub_self]
    have hz : x - y = 0 := (Submodule.mem_bot R).mp (hk ▸ h)
    exact sub_eq_zero.mp hz

/-- The literal image is the whole target exactly when the map is surjective. -/
theorem surjective_iff_image_eq_top (A : U →ₗ[R] V) :
    Function.Surjective A ↔ Projection.image A = ⊤ := by
  constructor
  · intro hA
    apply Submodule.ext
    intro y
    constructor
    · intro _
      trivial
    · intro _
      exact hA y
  · intro hi y
    change y ∈ Projection.image A
    rw [hi]
    trivial

/-- Exercise B.14(d), injective case. -/
theorem injective_comp (A : U →ₗ[R] V) (B : V →ₗ[R] W)
    (hA : Function.Injective A) (hB : Function.Injective B) :
    Function.Injective (B.comp A) := by
  intro x y h
  exact hA (hB h)

/-- Exercise B.14(d), surjective case: both witnesses stay inside the proof. -/
theorem surjective_comp (A : U →ₗ[R] V) (B : V →ₗ[R] W)
    (hA : Function.Surjective A) (hB : Function.Surjective B) :
    Function.Surjective (B.comp A) := by
  intro z
  rcases hB z with ⟨y, hy⟩
  rcases hA y with ⟨x, hx⟩
  exact ⟨x, (congrArg B hx).trans hy⟩

/-- Exercise B.14(e): a surjective composite has a surjective second factor. -/
theorem surjective_of_surjective_comp (A : U →ₗ[R] V) (B : V →ₗ[R] W)
    (h : Function.Surjective (B.comp A)) : Function.Surjective B := by
  intro z
  rcases h z with ⟨x, hx⟩
  exact ⟨A x, hx⟩

/-- Exercise B.14(f): an injective composite has an injective first factor. -/
theorem injective_of_injective_comp (A : U →ₗ[R] V) (B : V →ₗ[R] W)
    (h : Function.Injective (B.comp A)) : Function.Injective A := by
  intro x y hxy
  exact h (congrArg B hxy)

/-- The literal image of a composite lies in the image of its second factor. -/
theorem image_comp_le (A : U →ₗ[R] V) (B : V →ₗ[R] W) :
    Projection.image (B.comp A) ≤ Projection.image B := by
  rintro z ⟨x, hx⟩
  exact ⟨A x, hx⟩

/-- An injective second factor leaves the first factor's kernel unchanged. -/
theorem kernel_comp_of_injective (A : U →ₗ[R] V) (B : V →ₗ[R] W)
    (hB : Function.Injective B) : LinearMap.ker (B.comp A) = LinearMap.ker A := by
  apply Submodule.ext
  intro x
  constructor
  · intro hx
    apply hB
    exact hx.trans B.map_zero.symm
  · intro hx
    change B (A x) = 0
    rw [show A x = 0 from hx, B.map_zero]

/-- A surjective first factor leaves the second factor's image unchanged. -/
theorem image_comp_of_surjective (A : U →ₗ[R] V) (B : V →ₗ[R] W)
    (hA : Function.Surjective A) : Projection.image (B.comp A) = Projection.image B := by
  apply Submodule.ext
  intro z
  constructor
  · intro hz
    exact image_comp_le A B hz
  · rintro ⟨y, hy⟩
    rcases hA y with ⟨x, hx⟩
    exact ⟨x, (congrArg B hx).trans hy⟩

/-- The coordinate inclusion used in both counterexamples. -/
def includeLeft : R →ₗ[R] R × R where
  toFun x := (x, 0)
  map_add' _ _ := Prod.ext rfl (zero_add 0).symm
  map_smul' c _ := Prod.ext rfl (smul_zero c).symm

/-- Its explicit left inverse. -/
def projectLeft : (R × R) →ₗ[R] R where
  toFun x := x.1
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

@[simp] theorem projectLeft_includeLeft (x : R) : projectLeft (includeLeft x) = x := rfl

theorem composite_eq_id : (projectLeft : R × R →ₗ[R] R).comp includeLeft = LinearMap.id := rfl

variable [Nontrivial R]

/-- Exercise B.14(e): the first factor need not be surjective. -/
theorem includeLeft_not_surjective : ¬ Function.Surjective (includeLeft : R →ₗ[R] R × R) := by
  intro h
  rcases h (0, 1) with ⟨x, hx⟩
  exact zero_ne_one (congrArg Prod.snd hx)

/-- Exercise B.14(f): the second factor need not be injective. -/
theorem projectLeft_not_injective : ¬ Function.Injective (projectLeft : R × R →ₗ[R] R) := by
  intro h
  have he : ((0 : R), (0 : R)) = ((0 : R), (1 : R)) := h (show projectLeft (0, 0) = projectLeft (0, 1) from rfl)
  exact zero_ne_one (congrArg Prod.snd he)

/-- One explicit pair simultaneously supplies both textbook counterexamples. -/
theorem exists_counterexamples :
    ∃ (A : R →ₗ[R] R × R) (B : R × R →ₗ[R] R),
      B.comp A = LinearMap.id ∧ ¬ Function.Surjective A ∧ ¬ Function.Injective B :=
  ⟨includeLeft, projectLeft, composite_eq_id, includeLeft_not_surjective, projectLeft_not_injective⟩

end Lee.ChoiceFree.LinearMaps
end -- Close the original anonymous public section.
end LeeChoiceFreePart07

/-! Part 8: Lee.LinearAlgebra.ChoiceFreeBilinear
Source SHA256: 635aa3d7cb48364ec19f245a4fd7ffae1c544cd40ccac5debb853721e4f29141
-/
section LeeChoiceFreePart08





/-!
# Symmetric and alternating parts of genuine bilinear forms

This is the degree-two case of Introduction to Smooth Manifolds, Proposition
12.14 (symmetrization) and Proposition 14.3 (alternation), including the explicit
formula of Example 14.2.  It also gives the unique symmetric-plus-alternating
decomposition and its compatibility with linear pullback.

The definitions use native `LinearMap.BilinForm`, `IsSymm`, and `IsAlt`.
They work in arbitrary dimension over every characteristic-zero field.  The
general degree-k permutation averages and smooth tensor fields are not claimed
by this module.
-/

@[expose] public section

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

namespace Lee.ChoiceFree.Bilinear

open LinearMap (BilinForm)

variable {R V W : Type*} [Field R]
  [AddCommGroup V] [Module R V] [AddCommGroup W] [Module R W]

local instance directInv : Inv R := DivisionRing.toDivInvMonoid.toInv

/-- Exchanging the two arguments, as an actual linear endomorphism. -/
def transpose : BilinForm R V →ₗ[R] BilinForm R V :=
  LinearMap.BilinForm.flipHom.toLinearMap

@[simp] theorem transpose_apply (B : BilinForm R V) (x y : V) :
    transpose B x y = B y x := rfl

theorem transpose_involutive : Function.Involutive (transpose : BilinForm R V →ₗ[R] _) := by
  intro B
  apply LinearMap.ext
  intro x
  apply LinearMap.ext
  intro y
  rfl

/-- Symmetrization of a bilinear form. -/
def symmetrize : BilinForm R V →ₗ[R] BilinForm R V := Involution.plus (R := R) (V := BilinForm R V) transpose

/-- Alternation of a bilinear form. -/
def alternate : BilinForm R V →ₗ[R] BilinForm R V := Involution.minus (R := R) (V := BilinForm R V) transpose

@[simp] theorem symmetrize_apply (B : BilinForm R V) (x y : V) :
    symmetrize B x y = (2 : R)⁻¹ * (B x y + B y x) := rfl

@[simp] theorem alternate_apply (B : BilinForm R V) (x y : V) :
    alternate B x y = (2 : R)⁻¹ * (B x y - B y x) := rfl

/-- Proposition 12.14(a), in degree two. -/
theorem symmetrize_isSymm (B : BilinForm R V) : (symmetrize B).IsSymm := by
  constructor
  intro x y
  rw [symmetrize_apply, symmetrize_apply, add_comm]

/-- Proposition 14.3(a), in degree two. -/
theorem alternate_isAlt (B : BilinForm R V) : (alternate B).IsAlt := by
  intro x
  rw [alternate_apply, sub_self, mul_zero]

theorem fixed_iff_isSymm (B : BilinForm R V) :
    B ∈ Involution.fixed (R := R) (V := BilinForm R V) transpose ↔ B.IsSymm := by
  constructor
  · intro h
    constructor
    intro x y
    exact (congrArg (fun A : BilinForm R V => A x y) h).symm
  · intro h
    apply LinearMap.ext
    intro x
    apply LinearMap.ext
    intro y
    exact (h.eq x y).symm

/-- Alternation implies sign reversal without a classical subtraction lemma. -/
theorem transpose_eq_neg_of_isAlt (B : BilinForm R V) (hB : B.IsAlt) :
    transpose B = -B := by
  apply LinearMap.ext
  intro x
  apply LinearMap.ext
  intro y
  change B y x = -B x y
  have h := hB (x + y)
  change B (x + y) (x + y) = 0 at h
  simp only [map_add, LinearMap.add_apply, hB x, hB y, zero_add, add_zero] at h
  exact eq_neg_of_add_eq_zero_left h

/-- Alternating forms have zero symmetric part. -/
theorem symmetrize_of_isAlt (B : BilinForm R V) (hB : B.IsAlt) : symmetrize B = 0 := by
  apply LinearMap.ext
  intro x
  apply LinearMap.ext
  intro y
  have h : B y x = -B x y := congrArg (fun A : BilinForm R V => A x y)
    (transpose_eq_neg_of_isAlt B hB)
  change symmetrize B x y = 0
  rw [symmetrize_apply, h, add_neg_cancel, mul_zero]

/-- Symmetric forms have zero alternating part. -/
theorem alternate_of_isSymm (B : BilinForm R V) (hB : B.IsSymm) : alternate B = 0 := by
  apply LinearMap.ext
  intro x
  apply LinearMap.ext
  intro y
  change alternate B x y = 0
  rw [alternate_apply, hB.eq x y, sub_self, mul_zero]

variable [CharZero R]

/-- Cancellation of the explicit scalar one-half. -/
theorem half_add_self (a : R) : (2 : R)⁻¹ * (a + a) = a := by
  rw [← two_mul a, ← mul_assoc, inv_mul_cancel₀ (two_ne_zero : (2 : R) ≠ 0), one_mul]

/-- Proposition 12.14(b), in degree two. -/
theorem symmetrize_eq_iff (B : BilinForm R V) : symmetrize B = B ↔ B.IsSymm := by
  constructor
  · intro h
    exact h ▸ symmetrize_isSymm B
  · intro h
    apply LinearMap.ext
    intro x
    apply LinearMap.ext
    intro y
    rw [symmetrize_apply, ← h.eq x y, half_add_self]

/-- Proposition 14.3(b), in degree two. -/
theorem alternate_eq_iff (B : BilinForm R V) : alternate B = B ↔ B.IsAlt := by
  constructor
  · intro h
    exact h ▸ alternate_isAlt B
  · intro h
    apply LinearMap.ext
    intro x
    apply LinearMap.ext
    intro y
    have he : B y x = -B x y := congrArg (fun A : BilinForm R V => A x y)
      (transpose_eq_neg_of_isAlt B h)
    rw [alternate_apply, he, sub_neg_eq_add, half_add_self]

theorem antiFixed_iff_isAlt (B : BilinForm R V) :
    B ∈ Involution.antiFixed (R := R) (V := BilinForm R V) transpose ↔ B.IsAlt := by
  constructor
  · intro h x
    have he : B x x = -B x x := congrArg (fun A : BilinForm R V => A x x) h
    have hz : B x x + B x x = 0 :=
      (congrArg (fun z => z + B x x) he).trans (neg_add_cancel _)
    calc
      B x x = (2 : R)⁻¹ * (B x x + B x x) := (half_add_self _).symm
      _ = 0 := by rw [hz, mul_zero]
  · exact transpose_eq_neg_of_isAlt B

theorem symmetrize_add_alternate (B : BilinForm R V) : symmetrize B + alternate B = B := by
  apply LinearMap.ext
  intro x
  apply LinearMap.ext
  intro y
  change symmetrize B x y + alternate B x y = B x y
  rw [symmetrize_apply, alternate_apply, ← mul_add]
  have he : (B x y + B y x) + (B x y - B y x) = B x y + B x y := by abel
  rw [he, half_add_self]

theorem symmetrize_idempotent (B : BilinForm R V) : symmetrize (symmetrize B) = symmetrize B :=
  (symmetrize_eq_iff _).mpr (symmetrize_isSymm B)

theorem alternate_idempotent (B : BilinForm R V) : alternate (alternate B) = alternate B :=
  (alternate_eq_iff _).mpr (alternate_isAlt B)

omit [CharZero R] in
theorem symmetrize_alternate (B : BilinForm R V) : symmetrize (alternate B) = 0 :=
  symmetrize_of_isAlt _ (alternate_isAlt B)

omit [CharZero R] in
theorem alternate_symmetrize (B : BilinForm R V) : alternate (symmetrize B) = 0 :=
  alternate_of_isSymm _ (symmetrize_isSymm B)

/-- A form which is both symmetric and alternating vanishes. -/
theorem eq_zero_of_isSymm_of_isAlt (B : BilinForm R V) (hs : B.IsSymm) (ha : B.IsAlt) : B = 0 :=
  ((symmetrize_eq_iff B).mpr hs).symm.trans (symmetrize_of_isAlt B ha)

/-- The two summands in a symmetric-plus-alternating decomposition are forced. -/
theorem decomposition_unique (B S A : BilinForm R V) (hS : S.IsSymm) (hA : A.IsAlt)
    (h : S + A = B) : S = symmetrize B ∧ A = alternate B := by
  have hs := congrArg symmetrize h
  rw [symmetrize.map_add, (symmetrize_eq_iff S).mpr hS,
    symmetrize_of_isAlt A hA, add_zero] at hs
  have ha := congrArg alternate h
  rw [alternate.map_add, alternate_of_isSymm S hS,
    (alternate_eq_iff A).mpr hA, zero_add] at ha
  exact ⟨hs, ha⟩

/-- Every form has exactly one symmetric-plus-alternating pair of summands. -/
theorem existsUnique_decomposition (B : BilinForm R V) :
    ∃! p : BilinForm R V × BilinForm R V,
      p.1.IsSymm ∧ p.2.IsAlt ∧ p.1 + p.2 = B := by
  refine ⟨(symmetrize B, alternate B),
    ⟨symmetrize_isSymm B, alternate_isAlt B, symmetrize_add_alternate B⟩, ?_⟩
  intro p hp
  have h := decomposition_unique B p.1 p.2 hp.1 hp.2.1 hp.2.2
  exact Prod.ext h.1 h.2

omit [CharZero R] in
/-- Linear pullback of a bilinear form, with its pointwise formula. -/
def pullback (F : V →ₗ[R] W) : BilinForm R W →ₗ[R] BilinForm R V where
  toFun B := B.compl₁₂ F F
  map_add' B C := by
    apply LinearMap.ext
    intro x
    apply LinearMap.ext
    intro y
    rfl
  map_smul' c B := by
    apply LinearMap.ext
    intro x
    apply LinearMap.ext
    intro y
    rfl

omit [CharZero R] in
@[simp] theorem pullback_apply (F : V →ₗ[R] W) (B : BilinForm R W) (x y : V) :
    pullback F B x y = B (F x) (F y) := rfl

omit [CharZero R] in
theorem pullback_symmetrize (F : V →ₗ[R] W) (B : BilinForm R W) :
    pullback F (symmetrize B) = symmetrize (pullback F B) := by
  apply LinearMap.ext
  intro x
  apply LinearMap.ext
  intro y
  rfl

omit [CharZero R] in
theorem pullback_alternate (F : V →ₗ[R] W) (B : BilinForm R W) :
    pullback F (alternate B) = alternate (pullback F B) := by
  apply LinearMap.ext
  intro x
  apply LinearMap.ext
  intro y
  rfl

end Lee.ChoiceFree.Bilinear
end -- Close the original anonymous public section.
end LeeChoiceFreePart08

/-! Part 9: Lee.Lie.ChoiceFreeSymmetricPair
Source SHA256: 48efebaee0bde16567b29b8f2d03de8b0d382366ff81b5909f6d4b953032cb52
-/
section LeeChoiceFreePart09





/-!
# Explicit eigenspace decomposition for symmetric pairs

This module contains the original symmetric-pair constructions and theorems
with their hypotheses unchanged. All eigenspaces, projections, and inverse
maps are explicit; no complement or basis is selected. The native Killing-form
specialization is in `Lee.Lie.SymmetricPairDecomposition`.
-/

@[expose] public section

set_option autoImplicit false

namespace Lee.Lie.SymmetricPair

variable {R L : Type*} [Field R] [CharZero R] [LieRing L] [LieAlgebra R L]

/-- Use the inverse operation already supplied by the field. -/
local instance directInv : Inv R := DivisionRing.toDivInvMonoid.toInv

/-- The actual fixed-point Lie subalgebra of a Lie automorphism. -/
def fixedSubalgebra (σ : L ≃ₗ⁅R⁆ L) : LieSubalgebra R L where
  carrier := {x | σ x = x}
  zero_mem' := map_zero σ
  add_mem' := by
    intro x y hx hy
    change σ x = x at hx
    change σ y = y at hy
    change σ (x + y) = x + y
    rw [map_add, hx, hy]
  smul_mem' := by
    intro a x hx
    change σ x = x at hx
    change σ (a • x) = a • x
    rw [map_smul, hx]
  lie_mem' := by
    intro x y hx hy
    change σ x = x at hx
    change σ y = y at hy
    change σ ⁅x, y⁆ = ⁅x, y⁆
    rw [σ.map_lie, hx, hy]

/-- The minus-one eigenspace; it is a linear subspace, generally not a subalgebra. -/
def antiFixedSubmodule (σ : L ≃ₗ⁅R⁆ L) : Submodule R L where
  carrier := {x | σ x = -x}
  zero_mem' := by simp
  add_mem' := by
    intro x y hx hy
    change σ x = -x at hx
    change σ y = -y at hy
    change σ (x + y) = -(x + y)
    rw [map_add, hx, hy, neg_add]
  smul_mem' := by
    intro a x hx
    change σ x = -x at hx
    change σ (a • x) = -(a • x)
    rw [map_smul, hx, smul_neg]

@[simp] theorem mem_fixedSubalgebra (σ : L ≃ₗ⁅R⁆ L) {x : L} :
    x ∈ fixedSubalgebra σ ↔ σ x = x := Iff.rfl

@[simp] theorem mem_antiFixedSubmodule (σ : L ≃ₗ⁅R⁆ L) {x : L} :
    x ∈ antiFixedSubmodule σ ↔ σ x = -x := Iff.rfl

/-- Projection onto the plus-one eigenspace, constructed by averaging. -/
def plusProjection (σ : L ≃ₗ⁅R⁆ L) : L →ₗ[R] L :=
  Lee.ChoiceFree.Involution.plus σ.toLinearMap

/-- Projection onto the minus-one eigenspace. -/
def minusProjection (σ : L ≃ₗ⁅R⁆ L) : L →ₗ[R] L :=
  Lee.ChoiceFree.Involution.minus σ.toLinearMap

@[simp] theorem plusProjection_apply (σ : L ≃ₗ⁅R⁆ L) (x : L) :
    plusProjection σ x = (2 : R)⁻¹ • (x + σ x) := rfl

@[simp] theorem minusProjection_apply (σ : L ≃ₗ⁅R⁆ L) (x : L) :
    minusProjection σ x = (2 : R)⁻¹ • (x - σ x) := rfl

variable (σ : L ≃ₗ⁅R⁆ L) (hσ : Function.Involutive σ)

include hσ

@[simp] theorem plusProjection_mem (x : L) :
    plusProjection σ x ∈ fixedSubalgebra σ := by
  change σ ((2 : R)⁻¹ • (x + σ x)) = (2 : R)⁻¹ • (x + σ x)
  rw [map_smul, map_add, hσ x, add_comm (σ x) x]

@[simp] theorem minusProjection_mem (x : L) :
    minusProjection σ x ∈ antiFixedSubmodule σ := by
  change σ ((2 : R)⁻¹ • (x - σ x)) = -((2 : R)⁻¹ • (x - σ x))
  rw [map_smul, show σ (x - σ x) = σ x - σ (σ x) from
    Lee.ChoiceFree.Projection.map_sub σ.toLinearMap x (σ x), hσ x]
  simp only [← smul_neg, neg_sub]

omit hσ in
@[simp] theorem plus_add_minus (x : L) :
    plusProjection σ x + minusProjection σ x = x := by
  exact Lee.ChoiceFree.Involution.plus_add_minus σ.toLinearMap x

omit hσ in
@[simp] theorem plus_sub_minus (x : L) :
    plusProjection σ x - minusProjection σ x = σ x := by
  exact Lee.ChoiceFree.Involution.plus_sub_minus σ.toLinearMap x

omit hσ in
@[simp] theorem plusProjection_of_fixed {x : L} (hx : x ∈ fixedSubalgebra σ) :
    plusProjection σ x = x := by
  exact Lee.ChoiceFree.Involution.plus_fixed σ.toLinearMap hx

omit hσ in
@[simp] theorem minusProjection_of_fixed {x : L} (hx : x ∈ fixedSubalgebra σ) :
    minusProjection σ x = 0 := by
  simp [minusProjection_apply, (mem_fixedSubalgebra σ).mp hx]

omit hσ in
@[simp] theorem plusProjection_of_antiFixed {x : L}
    (hx : x ∈ antiFixedSubmodule σ) : plusProjection σ x = 0 := by
  simp [plusProjection_apply, (mem_antiFixedSubmodule σ).mp hx]

omit hσ in
@[simp] theorem minusProjection_of_antiFixed {x : L}
    (hx : x ∈ antiFixedSubmodule σ) : minusProjection σ x = x := by
  exact Lee.ChoiceFree.Involution.minus_antiFixed σ.toLinearMap hx

@[simp] theorem plusProjection_idempotent (x : L) :
    plusProjection σ (plusProjection σ x) = plusProjection σ x :=
  plusProjection_of_fixed σ (plusProjection_mem σ hσ x)

@[simp] theorem minusProjection_idempotent (x : L) :
    minusProjection σ (minusProjection σ x) = minusProjection σ x :=
  minusProjection_of_antiFixed σ (minusProjection_mem σ hσ x)

@[simp] theorem plusProjection_minusProjection (x : L) :
    plusProjection σ (minusProjection σ x) = 0 :=
  plusProjection_of_antiFixed σ (minusProjection_mem σ hσ x)

@[simp] theorem minusProjection_plusProjection (x : L) :
    minusProjection σ (plusProjection σ x) = 0 :=
  minusProjection_of_fixed σ (plusProjection_mem σ hσ x)

omit hσ in
/-- Distinct signs have trivial intersection in characteristic different from two. -/
theorem eq_zero_of_fixed_of_antiFixed {x : L}
    (hx : x ∈ fixedSubalgebra σ) (hx' : x ∈ antiFixedSubmodule σ) : x = 0 := by
  exact (plusProjection_of_fixed σ hx).symm.trans (plusProjection_of_antiFixed σ hx')

/-- Every vector has a unique sum of a fixed vector and an anti-fixed vector. -/
theorem existsUnique_decomposition (x : L) :
    ∃! y : fixedSubalgebra σ × antiFixedSubmodule σ,
      (y.1 : L) + (y.2 : L) = x := by
  refine ⟨(⟨plusProjection σ x, plusProjection_mem σ hσ x⟩,
    ⟨minusProjection σ x, minusProjection_mem σ hσ x⟩), plus_add_minus σ x, ?_⟩
  intro y hy
  apply Prod.ext
  · apply Subtype.ext
    have hp := congrArg (plusProjection σ) hy
    simpa only [map_add, plusProjection_of_fixed σ y.1.property,
      plusProjection_of_antiFixed σ y.2.property, add_zero] using hp
  · apply Subtype.ext
    have hm := congrArg (minusProjection σ) hy
    simpa only [map_add, minusProjection_of_fixed σ y.1.property,
      minusProjection_of_antiFixed σ y.2.property, zero_add] using hm

section Complementarity

/-- Use only the native inclusion order, without the complete-lattice bundle. -/
local instance submodulePartialOrder : PartialOrder (Submodule R L) :=
  Submodule.instPartialOrder

/-- The native zero and whole submodules give the required bounded order. -/
local instance submoduleBoundedOrder : BoundedOrder (Submodule R L) where
  top := ⊤
  bot := ⊥
  le_top _ _ _ := trivial
  bot_le P x hx := by
    change x = 0 at hx
    exact hx.symm ▸ P.zero_mem

/-- The actual eigenspaces are complementary. -/
theorem isCompl_fixed_antiFixed :
    IsCompl (fixedSubalgebra σ).toSubmodule (antiFixedSubmodule σ) := by
  constructor
  · intro P hf ha x hx
    exact eq_zero_of_fixed_of_antiFixed σ (hf hx) (ha hx)
  · intro P hf ha x _
    rw [← plus_add_minus σ x]
    exact P.add_mem (hf (plusProjection_mem σ hσ x)) (ha (minusProjection_mem σ hσ x))

end Complementarity

/-- Explicit linear equivalence with the two eigenspaces; no complement is chosen. -/
def decompositionEquiv : L ≃ₗ[R] fixedSubalgebra σ × antiFixedSubmodule σ where
  toFun x := (⟨plusProjection σ x, plusProjection_mem σ hσ x⟩,
    ⟨minusProjection σ x, minusProjection_mem σ hσ x⟩)
  invFun y := (y.1 : L) + (y.2 : L)
  left_inv := plus_add_minus σ
  right_inv y := by
    apply Prod.ext <;> apply Subtype.ext
    · simp only [map_add, plusProjection_of_fixed σ y.1.property,
        plusProjection_of_antiFixed σ y.2.property, add_zero]
    · simp only [map_add, minusProjection_of_fixed σ y.1.property,
        minusProjection_of_antiFixed σ y.2.property, zero_add]
  map_add' x y := by
    apply Prod.ext <;> apply Subtype.ext
    · exact (plusProjection σ).map_add x y
    · exact (minusProjection σ).map_add x y
  map_smul' a x := by
    apply Prod.ext <;> apply Subtype.ext
    · exact (plusProjection σ).map_smul a x
    · exact (minusProjection σ).map_smul a x

omit hσ in
/-- The fixed algebra acts on the anti-fixed subspace by brackets. -/
theorem lie_fixed_antiFixed {x y : L}
    (hx : x ∈ fixedSubalgebra σ) (hy : y ∈ antiFixedSubmodule σ) :
    ⁅x, y⁆ ∈ antiFixedSubmodule σ := by
  change σ ⁅x, y⁆ = -⁅x, y⁆
  rw [σ.map_lie, (mem_fixedSubalgebra σ).mp hx, (mem_antiFixedSubmodule σ).mp hy, lie_neg]

omit hσ in
theorem lie_antiFixed_fixed {x y : L}
    (hx : x ∈ antiFixedSubmodule σ) (hy : y ∈ fixedSubalgebra σ) :
    ⁅x, y⁆ ∈ antiFixedSubmodule σ := by
  change σ ⁅x, y⁆ = -⁅x, y⁆
  rw [σ.map_lie, (mem_antiFixedSubmodule σ).mp hx, (mem_fixedSubalgebra σ).mp hy, neg_lie]

omit hσ in
/-- The bracket of two anti-fixed vectors belongs to the fixed algebra. -/
theorem lie_antiFixed_antiFixed {x y : L}
    (hx : x ∈ antiFixedSubmodule σ) (hy : y ∈ antiFixedSubmodule σ) :
    ⁅x, y⁆ ∈ fixedSubalgebra σ := by
  change σ ⁅x, y⁆ = ⁅x, y⁆
  rw [σ.map_lie, (mem_antiFixedSubmodule σ).mp hx, (mem_antiFixedSubmodule σ).mp hy,
    neg_lie, lie_neg, neg_neg]

omit hσ in
/-- The minus-one eigenspace is a Lie triple system. -/
theorem lie_triple_antiFixed {x y z : L}
    (hx : x ∈ antiFixedSubmodule σ) (hy : y ∈ antiFixedSubmodule σ)
    (hz : z ∈ antiFixedSubmodule σ) : ⁅⁅x, y⁆, z⁆ ∈ antiFixedSubmodule σ :=
  lie_fixed_antiFixed σ (lie_antiFixed_antiFixed σ hx hy) hz

omit hσ in
/-- Every automorphism-invariant bilinear form makes the two signs orthogonal. -/
theorem invariant_bilinear_fixed_antiFixed
    (B : L →ₗ[R] L →ₗ[R] R)
    (hB : ∀ x y, B (σ x) (σ y) = B x y)
    {x y : L} (hx : x ∈ fixedSubalgebra σ) (hy : y ∈ antiFixedSubmodule σ) :
    B x y = 0 := by
  have h := hB x y
  rw [(mem_fixedSubalgebra σ).mp hx, (mem_antiFixedSubmodule σ).mp hy, map_neg] at h
  have hadd : B x y + B x y = 0 := by
    calc
      B x y + B x y = -B x y + B x y := congrArg (fun z => z + B x y) h.symm
      _ = 0 := neg_add_cancel (B x y)
  calc
    B x y = (2 : R)⁻¹ • (B x y + B x y) :=
      (Lee.ChoiceFree.Involution.half_double (R := R) (B x y)).symm
    _ = 0 := by rw [hadd, smul_zero]

end Lee.Lie.SymmetricPair
end -- Close the original anonymous public section.
end LeeChoiceFreePart09

/-! Part 10: Lee.Constructive.UniqueChoiceDescent
Source SHA256: 2ae4720a54f6b5d4783474c63d39fa1d8a54006932c462ace650fbd8e4f23881
-/
section LeeChoiceFreePart10




/-!
# Exact unique-choice boundaries for inverse and descent interfaces

The principles defined below are propositions to be compared, not axioms or
instances. In particular, proving their equivalence does not prove any one of
them unconditionally. Actual preimage data give constructive inverse and
descent constructions; mere surjectivity remains a proposition.

All statements use the actual native function, inverse, equivalence, and
finite-type interfaces. There is no selected representative hidden in a
definition, and no new axiom is introduced.
-/

@[expose] public section

namespace Lee.Constructive.UniqueChoiceDescent

universe u v w z

/-- Propositional simultaneous selection from uniquely inhabited relations. -/
def UniqueChoice : Prop :=
  ∀ (A B : Type u) (R : A → B → Prop),
    (∀ a, ∃! b, R a b) → ∃ f : A → B, ∀ a, R a (f a)

/-- The dependent-family version of propositional unique choice. -/
def DependentUniqueChoice : Prop :=
  ∀ (I : Type u) (B : I → Type u) (R : (i : I) → B i → Prop),
    (∀ i, ∃! b, R i b) → ∃ f : (i : I) → B i, ∀ i, R i (f i)

/-- Existence of an actual two-sided inverse for every native bijection. -/
def AllBijectionsInvertible : Prop :=
  ∀ (A B : Type u) (f : A → B), Function.Bijective f →
    ∃ g : B → A, Function.LeftInverse g f ∧ Function.RightInverse g f

/-- Existence of descents through arbitrary surjections, for functions constant
on their fibres. This asserts neither a section nor an inverse to the surjection. -/
def SurjectiveDescent : Prop :=
  ∀ (A B C : Type u) (q : A → B), Function.Surjective q →
    ∀ f : A → C, (∀ a a', q a = q a' → f a = f a') →
      ∃ g : B → C, ∀ a, g (q a) = f a

/-- Propositional simultaneous selection from inhabited subsingleton fibres. -/
def SubsingletonIndexedChoice : Prop :=
  ∀ (I : Type u) (B : I → Type u),
    (∀ i, Subsingleton (B i)) → (∀ i, Nonempty (B i)) →
      Nonempty ((i : I) → B i)

theorem allBijectionsInvertible_of_uniqueChoice (h : UniqueChoice.{u}) :
    AllBijectionsInvertible.{u} := by
  intro A B f hf
  obtain ⟨g, hg⟩ := h B A (fun b a => f a = b) (by
    intro b
    obtain ⟨a, ha⟩ := hf.2 b
    exact ⟨a, ha, fun a' ha' => hf.1 (ha'.trans ha.symm)⟩)
  exact ⟨g, fun a => hf.1 (hg (f a)), hg⟩

theorem uniqueChoice_of_allBijectionsInvertible
    (h : AllBijectionsInvertible.{u}) : UniqueChoice.{u} := by
  intro A B R hR
  let G := {p : A × B // R p.1 p.2}
  let q : G → A := fun x => x.val.1
  have hq : Function.Bijective q := by
    constructor
    · intro x y he
      rcases x with ⟨⟨a, b⟩, hb⟩
      rcases y with ⟨⟨a', b'⟩, hb'⟩
      change a = a' at he
      cases he
      obtain ⟨c, _, hc⟩ := hR a
      have hbb' : b = b' := (hc b hb).trans (hc b' hb').symm
      cases hbb'
      rfl
    · intro a
      obtain ⟨b, hb, _⟩ := hR a
      exact ⟨⟨⟨a, b⟩, hb⟩, rfl⟩
  obtain ⟨s, _, hs⟩ := h G A q hq
  refine ⟨fun a => (s a).val.2, ?_⟩
  intro a
  have hp := (s a).property
  exact (congrArg (fun a' => R a' (s a).val.2) (hs a)).mp hp

theorem surjectiveDescent_of_uniqueChoice (h : UniqueChoice.{u}) :
    SurjectiveDescent.{u} := by
  intro A B C q hq f hf
  obtain ⟨g, hg⟩ := h B C (fun b c => ∃ a, q a = b ∧ f a = c) (by
    intro b
    obtain ⟨a, ha⟩ := hq b
    refine ⟨f a, ⟨a, ha, rfl⟩, ?_⟩
    intro c hc
    obtain ⟨a', ha', hfa'⟩ := hc
    exact hfa'.symm.trans (hf a' a (ha'.trans ha.symm)))
  refine ⟨g, ?_⟩
  intro a
  obtain ⟨a', ha', hfa'⟩ := hg (q a)
  exact hfa'.symm.trans (hf a' a ha')

theorem allBijectionsInvertible_of_surjectiveDescent
    (h : SurjectiveDescent.{u}) : AllBijectionsInvertible.{u} := by
  intro A B f hf
  obtain ⟨g, hg⟩ := h A B A f hf.2 (fun a => a)
    (fun a a' he => hf.1 he)
  refine ⟨g, hg, ?_⟩
  intro b
  obtain ⟨a, ha⟩ := hf.2 b
  exact ha ▸ congrArg f (hg a)

theorem uniqueChoice_of_surjectiveDescent (h : SurjectiveDescent.{u}) :
    UniqueChoice.{u} :=
  uniqueChoice_of_allBijectionsInvertible (allBijectionsInvertible_of_surjectiveDescent h)

theorem surjectiveDescent_of_allBijectionsInvertible
    (h : AllBijectionsInvertible.{u}) : SurjectiveDescent.{u} :=
  surjectiveDescent_of_uniqueChoice (uniqueChoice_of_allBijectionsInvertible h)

theorem uniqueChoice_iff_allBijectionsInvertible :
    UniqueChoice.{u} ↔ AllBijectionsInvertible.{u} :=
  ⟨allBijectionsInvertible_of_uniqueChoice, uniqueChoice_of_allBijectionsInvertible⟩

theorem uniqueChoice_iff_surjectiveDescent :
    UniqueChoice.{u} ↔ SurjectiveDescent.{u} :=
  ⟨surjectiveDescent_of_uniqueChoice, uniqueChoice_of_surjectiveDescent⟩

theorem allBijectionsInvertible_iff_surjectiveDescent :
    AllBijectionsInvertible.{u} ↔ SurjectiveDescent.{u} :=
  ⟨surjectiveDescent_of_allBijectionsInvertible,
    allBijectionsInvertible_of_surjectiveDescent⟩

theorem uniqueChoice_of_dependentUniqueChoice (h : DependentUniqueChoice.{u}) :
    UniqueChoice.{u} :=
  fun A B R hR => h A (fun _ => B) R hR

theorem dependentUniqueChoice_of_allBijectionsInvertible
    (h : AllBijectionsInvertible.{u}) : DependentUniqueChoice.{u} := by
  intro I B R hR
  let G := (i : I) × {b : B i // R i b}
  let q : G → I := Sigma.fst
  have hq : Function.Bijective q := by
    constructor
    · intro x y he
      rcases x with ⟨i, b⟩
      rcases y with ⟨j, c⟩
      change i = j at he
      cases he
      obtain ⟨d, _, hd⟩ := hR i
      have hbc : b.val = c.val := (hd b.val b.property).trans
        (hd c.val c.property).symm
      cases Subtype.ext hbc
      rfl
    · intro i
      obtain ⟨b, hb, _⟩ := hR i
      exact ⟨⟨i, ⟨b, hb⟩⟩, rfl⟩
  obtain ⟨s, _, hs⟩ := h G I q hq
  let witnesses : (i : I) → {b : B i // R i b} :=
    fun i => (hs i) ▸ (s i).2
  exact ⟨fun i => (witnesses i).val, fun i => (witnesses i).property⟩

theorem dependentUniqueChoice_of_uniqueChoice (h : UniqueChoice.{u}) :
    DependentUniqueChoice.{u} :=
  dependentUniqueChoice_of_allBijectionsInvertible (allBijectionsInvertible_of_uniqueChoice h)

theorem dependentUniqueChoice_iff_uniqueChoice :
    DependentUniqueChoice.{u} ↔ UniqueChoice.{u} :=
  ⟨uniqueChoice_of_dependentUniqueChoice, dependentUniqueChoice_of_uniqueChoice⟩

theorem subsingletonIndexedChoice_of_dependentUniqueChoice
    (h : DependentUniqueChoice.{u}) : SubsingletonIndexedChoice.{u} := by
  intro I B hsub hne
  obtain ⟨f, _⟩ := h I B (fun _ _ => True) (by
    intro i
    cases hne i with
    | intro b => exact ⟨b, trivial, fun c _ => (hsub i).elim c b⟩)
  exact ⟨f⟩

theorem dependentUniqueChoice_of_subsingletonIndexedChoice
    (h : SubsingletonIndexedChoice.{u}) : DependentUniqueChoice.{u} := by
  intro I B R hR
  have hsub : ∀ i, Subsingleton {b : B i // R i b} := by
    intro i
    constructor
    intro b c
    obtain ⟨d, _, hd⟩ := hR i
    exact Subtype.ext ((hd b.val b.property).trans (hd c.val c.property).symm)
  have hne : ∀ i, Nonempty {b : B i // R i b} := by
    intro i
    obtain ⟨b, hb, _⟩ := hR i
    exact ⟨⟨b, hb⟩⟩
  cases h I (fun i => {b : B i // R i b}) hsub hne with
  | intro f => exact ⟨fun i => (f i).val, fun i => (f i).property⟩

theorem dependentUniqueChoice_iff_subsingletonIndexedChoice :
    DependentUniqueChoice.{u} ↔ SubsingletonIndexedChoice.{u} :=
  ⟨subsingletonIndexedChoice_of_dependentUniqueChoice,
    dependentUniqueChoice_of_subsingletonIndexedChoice⟩

/-- Unrestricted indexed choice implies unique choice; no converse is asserted. -/
theorem dependentUniqueChoice_of_indexedChoice
    (h : ChoiceBoundary.IndexedChoice.{u}) : DependentUniqueChoice.{u} := by
  intro I B R hR
  have hne : ∀ i, Nonempty {b : B i // R i b} := by
    intro i
    obtain ⟨b, hb, _⟩ := hR i
    exact ⟨⟨b, hb⟩⟩
  cases h I (fun i => {b : B i // R i b}) hne with
  | intro f => exact ⟨fun i => (f i).val, fun i => (f i).property⟩

/-- A data-valued unique-description operator. This is a type of operators,
not an operator supplied by the present development. -/
def UniqueDescription : Type (u + 1) :=
  ∀ (A : Type u) (R : A → Prop), (∃! a, R a) → {a : A // R a}

/-- A data-valued eliminator from `Nonempty`, restricted to subsingleton types.
Defining this type does not construct an inhabitant of it. -/
def SubsingletonEliminator : Type (u + 1) :=
  ∀ A : Type u, Subsingleton A → Nonempty A → A

def uniqueDescriptionOfSubsingletonEliminator (h : SubsingletonEliminator.{u}) :
    UniqueDescription.{u} := fun A R hR =>
  h {a : A // R a}
    ⟨fun a b => by
      obtain ⟨c, _, hc⟩ := hR
      exact Subtype.ext ((hc a.val a.property).trans (hc b.val b.property).symm)⟩
    (by obtain ⟨a, ha, _⟩ := hR; exact ⟨⟨a, ha⟩⟩)

def subsingletonEliminatorOfUniqueDescription (h : UniqueDescription.{u}) :
    SubsingletonEliminator.{u} := fun A hsub hne =>
  (h A (fun _ => True) (by
    cases hne with
    | intro a => exact ⟨a, trivial, fun b _ => hsub.elim b a⟩)).val

theorem uniqueDescription_subsingleton : Subsingleton UniqueDescription.{u} := by
  constructor
  intro d e
  funext A R hR
  apply Subtype.ext
  have unique : ∀ a b, R a → R b → a = b := by
    intro a b ha hb
    obtain ⟨c, _, hc⟩ := hR
    exact (hc a ha).trans (hc b hb).symm
  exact unique _ _ (d A R hR).property (e A R hR).property

theorem subsingletonEliminator_subsingleton :
    Subsingleton SubsingletonEliminator.{u} := by
  constructor
  intro d e
  funext A hsub hne
  exact hsub.elim _ _

/-- The two data-valued interfaces are equivalent as actual types; no
inhabitant of either interface is inferred from this equivalence. -/
def uniqueDescriptionEquivSubsingletonEliminator :
    UniqueDescription.{u} ≃ SubsingletonEliminator.{u} where
  toFun := subsingletonEliminatorOfUniqueDescription
  invFun := uniqueDescriptionOfSubsingletonEliminator
  left_inv := fun _ => uniqueDescription_subsingleton.elim _ _
  right_inv := fun _ => subsingletonEliminator_subsingleton.elim _ _

theorem nonempty_uniqueDescription_iff_subsingletonEliminator :
    Nonempty UniqueDescription.{u} ↔ Nonempty SubsingletonEliminator.{u} := by
  constructor
  · intro h
    cases h with
    | intro d => exact ⟨subsingletonEliminatorOfUniqueDescription d⟩
  · intro h
    cases h with
    | intro d => exact ⟨uniqueDescriptionOfSubsingletonEliminator d⟩

theorem dependentUniqueChoice_of_uniqueDescription (d : UniqueDescription.{u}) :
    DependentUniqueChoice.{u} := by
  intro I B R hR
  exact ⟨fun i => (d (B i) (R i) (hR i)).val,
    fun i => (d (B i) (R i) (hR i)).property⟩

theorem dependentUniqueChoice_of_nonempty_uniqueDescription
    (h : Nonempty UniqueDescription.{u}) : DependentUniqueChoice.{u} := by
  cases h with
  | intro d => exact dependentUniqueChoice_of_uniqueDescription d

/-- Finite search produces data because predicate decisions are data. The
inhabitation proof is used only to establish that the search cannot fail. -/
def findFinWitness {n : Nat} (P : Fin n → Prop)
    (dec : ∀ i, Decidable (P i)) (h : ∃ i, P i) : {i : Fin n // P i} :=
  Nat.rec (motive := fun n => (P : Fin n → Prop) →
      (∀ i, Decidable (P i)) → (∃ i, P i) → {i : Fin n // P i})
    (fun _ _ h => False.elim (h.elim (fun i _ => Fin.elim0 i)))
    (fun n recurse P dec h =>
      match dec 0 with
      | isTrue hzero => ⟨0, hzero⟩
      | isFalse hzero =>
        let tail := recurse (fun i : Fin n => P i.succ)
          (fun i => dec i.succ) (by
            obtain ⟨i, hi⟩ := h
            cases i using Fin.cases with
            | zero => exact False.elim (hzero hi)
            | succ i => exact ⟨i, hi⟩)
        ⟨tail.val.succ, tail.property⟩)
    n P dec h

theorem findFinWitness_spec {n : Nat} (P : Fin n → Prop)
    (dec : ∀ i, Decidable (P i)) (h : ∃ i, P i) :
    P (findFinWitness P dec h).val := (findFinWitness P dec h).property

/-- A uniform finite search works over an arbitrary, possibly infinite,
parameter type; no simultaneous selection axiom is used. -/
def finiteSearchWitnesses {I : Type u} {n : Nat} (R : I → Fin n → Prop)
    (dec : ∀ i j, Decidable (R i j)) (h : ∀ i, ∃ j, R i j) :
    (i : I) → {j : Fin n // R i j} :=
  fun i => findFinWitness (R i) (dec i) (h i)

theorem finiteSearchWitnesses_spec {I : Type u} {n : Nat} (R : I → Fin n → Prop)
    (dec : ∀ i j, Decidable (R i j)) (h : ∀ i, ∃ j, R i j) (i : I) :
    R i (finiteSearchWitnesses R dec h i).val :=
  (finiteSearchWitnesses R dec h i).property

/-- Finite *codomain* choice for an arbitrary parameter type, provided the
relation is decidable. Only a single finite enumeration is opened inside `Prop`. -/
theorem exists_witnesses_finite_codomain {I : Type u} {B : Type v} [Finite B]
    (R : I → B → Prop) (dec : ∀ i b, Decidable (R i b))
    (h : ∀ i, ∃ b, R i b) : ∃ f : I → B, ∀ i, R i (f i) := by
  obtain ⟨n, ⟨e⟩⟩ := Finite.exists_equiv_fin B
  have hex : ∀ i, ∃ j : Fin n, R i (e.symm j) := by
    intro i
    obtain ⟨b, hb⟩ := h i
    exact ⟨e b, (e.symm_apply_apply b).symm ▸ hb⟩
  let witnesses := finiteSearchWitnesses (fun i j => R i (e.symm j))
    (fun i j => dec i (e.symm j)) hex
  exact ⟨fun i => e.symm (witnesses i).val, fun i => (witnesses i).property⟩

section DataAndPositiveResults

variable {A : Type u} {B : Type v} {C : Type w} {D : Type z}

/-- An actual supplied family of preimages gives an actual section. -/
def sectionOfPreimages {q : A → B} (preimages : (b : B) → {a : A // q a = b}) :
    B → A := fun b => (preimages b).val

theorem sectionOfPreimages_rightInverse {q : A → B}
    (preimages : (b : B) → {a : A // q a = b}) :
    Function.RightInverse (sectionOfPreimages preimages) q :=
  fun b => (preimages b).property

theorem sectionOfPreimages_leftInverse {q : A → B} (hq : Function.Injective q)
    (preimages : (b : B) → {a : A // q a = b}) :
    Function.LeftInverse (sectionOfPreimages preimages) q :=
  fun a => hq (sectionOfPreimages_rightInverse preimages (q a))

/-- Native equivalence data constructed from injectivity and actual preimages. -/
def equivOfPreimages (q : A → B) (hq : Function.Injective q)
    (preimages : (b : B) → {a : A // q a = b}) : A ≃ B where
  toFun := q
  invFun := sectionOfPreimages preimages
  left_inv := sectionOfPreimages_leftInverse hq preimages
  right_inv := sectionOfPreimages_rightInverse preimages

theorem equivOfPreimages_apply (q : A → B) (hq : Function.Injective q)
    (preimages : (b : B) → {a : A // q a = b}) (a : A) :
    equivOfPreimages q hq preimages a = q a := rfl

theorem equivOfPreimages_symm_apply (q : A → B) (hq : Function.Injective q)
    (preimages : (b : B) → {a : A // q a = b}) (b : B) :
    (equivOfPreimages q hq preimages).symm b = (preimages b).val := rfl

/-- A surjection from a concrete finite type supplies actual preimages when
equality in the codomain is decidable; finite search performs the extraction. -/
def finitePreimages {n : Nat} [DecidableEq B] (q : Fin n → B)
    (hq : Function.Surjective q) : (b : B) → {i : Fin n // q i = b} :=
  fun b => findFinWitness (fun i => q i = b) (fun _ => inferInstance) (hq b)

theorem finitePreimages_spec {n : Nat} [DecidableEq B] (q : Fin n → B)
    (hq : Function.Surjective q) (b : B) :
    q (finitePreimages q hq b).val = b := (finitePreimages q hq b).property

/-- A concrete finite bijection has an actual computable inverse under the
stated decidable-equality hypothesis. -/
def finiteEquivOfBijective {n : Nat} [DecidableEq B] (q : Fin n → B)
    (hq : Function.Bijective q) : Fin n ≃ B :=
  equivOfPreimages q hq.1 (finitePreimages q hq.2)

theorem finiteEquivOfBijective_apply {n : Nat} [DecidableEq B] (q : Fin n → B)
    (hq : Function.Bijective q) (i : Fin n) :
    finiteEquivOfBijective q hq i = q i := rfl

/-- Evaluation along an actual section. The following theorem supplies its
descent law when the source function is constant on fibres. -/
def descentOfSection (s : B → A) (f : A → C) : B → C := fun b => f (s b)

theorem descentOfSection_apply (s : B → A) (f : A → C) (b : B) :
    descentOfSection s f b = f (s b) := rfl

theorem descentOfSection_comp {q : A → B} {s : B → A}
    (hs : Function.RightInverse s q) {f : A → C}
    (hf : ∀ a a', q a = q a' → f a = f a') (a : A) :
    descentOfSection s f (q a) = f a :=
  hf (s (q a)) a (hs (q a))

theorem descentOfSection_independent {q : A → B} {s t : B → A}
    (hs : Function.RightInverse s q) (ht : Function.RightInverse t q)
    {f : A → C} (hf : ∀ a a', q a = q a' → f a = f a') :
    descentOfSection s f = descentOfSection t f :=
  funext fun b => hf (s b) (t b) ((hs b).trans (ht b).symm)

theorem descentOfSection_postcompose (s : B → A) (f : A → C) (k : C → D) :
    descentOfSection s (fun a => k (f a)) = fun b => k (descentOfSection s f b) := rfl

theorem descentOfSection_iterated (s : B → A) (t : C → B) (f : A → D) :
    descentOfSection t (descentOfSection s f) = descentOfSection (fun c => s (t c)) f := rfl

/-- Surjectivity suffices for uniqueness of a descent; only its existence has
the unique-choice boundary isolated above. -/
theorem descent_unique {q : A → B} (hq : Function.Surjective q) {f : A → C}
    {g h : B → C} (hg : ∀ a, g (q a) = f a) (hh : ∀ a, h (q a) = f a) :
    g = h := by
  funext b
  obtain ⟨a, ha⟩ := hq b
  exact ha ▸ (hg a).trans (hh a).symm

theorem fibre_constant_of_descent {q : A → B} {f : A → C} {g : B → C}
    (hg : ∀ a, g (q a) = f a) : ∀ a a', q a = q a' → f a = f a' :=
  fun a a' he => (hg a).symm.trans ((congrArg g he).trans (hg a'))

theorem existsUnique_descent_iff_exists {q : A → B} (hq : Function.Surjective q)
    (f : A → C) :
    (∃! g : B → C, ∀ a, g (q a) = f a) ↔ ∃ g : B → C, ∀ a, g (q a) = f a := by
  constructor
  · intro h
    obtain ⟨g, hg, _⟩ := h
    exact ⟨g, hg⟩
  · intro h
    obtain ⟨g, hg⟩ := h
    exact ⟨g, hg, fun g' hg' => descent_unique hq hg' hg⟩

theorem existsUnique_descent_of_section {q : A → B} {s : B → A}
    (hs : Function.RightInverse s q) (f : A → C)
    (hf : ∀ a a', q a = q a' → f a = f a') :
    ∃! g : B → C, ∀ a, g (q a) = f a := by
  apply (existsUnique_descent_iff_exists (fun b => ⟨s b, hs b⟩) f).mpr
  exact ⟨descentOfSection s f, descentOfSection_comp hs hf⟩

/-- Positive finite-codomain descent uses the proved finite witness theorem,
without choosing arbitrary representatives from a surjectivity proof. -/
theorem existsUnique_descent_finite [Finite B] {q : A → B}
    (hq : Function.Surjective q) (f : A → C)
    (hf : ∀ a a', q a = q a' → f a = f a') :
    ∃! g : B → C, ∀ a, g (q a) = f a := by
  obtain ⟨s, hs⟩ := ChoiceBoundary.exists_section_finite q hq
  exact existsUnique_descent_of_section hs f hf

theorem exists_inverse_finite [Finite B] {q : A → B} (hq : Function.Bijective q) :
    ∃ s : B → A, Function.LeftInverse s q ∧ Function.RightInverse s q := by
  obtain ⟨s, hs⟩ := ChoiceBoundary.exists_section_finite q hq.2
  exact ⟨s, fun a => hq.1 (hs (q a)), hs⟩

end DataAndPositiveResults

end Lee.Constructive.UniqueChoiceDescent
end -- Close the original anonymous public section.
end LeeChoiceFreePart10

/-! Part 11: Lee.Topology.ChoiceFreeProduct
Source SHA256: 066062124977e8eb5c49709161d885fd4c619cdf88b45888a3e8bc6558070292
-/
section LeeChoiceFreePart11






/-!
# Binary products with Choice-free topology proofs

The carrier is the actual Cartesian product. Open sets are defined by open
rectangle neighbourhoods. Every union argument uses all available witnesses,
so neither neighbourhoods nor points of the factors are selected globally.

This proves the binary cases of Lee ITM Exercise 3.25, Theorems 3.27 and 3.30,
Corollary 3.28, Proposition 3.31(a,c), and Proposition 3.33. No nonemptiness,
separation, countability, or finite-dimensionality assumptions are imposed.
The product instance is local; Mathlib's global instances are unchanged.
-/

@[expose] public section

namespace Lee.Topology.ChoiceFree

open Set

universe u v w u' v'

variable {X : Type u} {Y : Type v} {Z : Type w}

/-- A set with an open neighbourhood inside it at each of its points is open.
The proof takes the union of all such neighbourhoods. -/
theorem isOpen_of_open_neighborhoods [TopologicalSpace X] (S : Set X)
    (h : ∀ x ∈ S, ∃ U : Set X, IsOpen U ∧ x ∈ U ∧ U ⊆ S) : IsOpen S := by
  let T : Set (Set X) := {U | IsOpen U ∧ U ⊆ S}
  have hT : IsOpen (⋃₀ T) := isOpen_sUnion (fun U hU => hU.1)
  have heq : ⋃₀ T = S := by
    apply Set.ext
    intro x
    constructor
    · rintro ⟨U, hU, hx⟩
      exact hU.2 hx
    · intro hx
      obtain ⟨U, hU, hxU, hUS⟩ := h x hx
      exact ⟨U, ⟨hU, hUS⟩, hxU⟩
  exact heq ▸ hT

/-- A constant propositional predicate defines an open subset, without deciding
the proposition. This also supplies a constructive constant-map proof. -/
theorem isOpen_constant_predicate [TopologicalSpace X] (P : Prop) :
    IsOpen {_x : X | P} := by
  apply isOpen_of_open_neighborhoods
  intro x hx
  exact ⟨univ, isOpen_univ, mem_univ x, fun _ _ => hx⟩

/-- Constant maps are continuous; no membership test in an open set is decided. -/
theorem continuous_constant [TopologicalSpace X] [TopologicalSpace Y] (y : Y) :
    Continuous (fun _ : X => y) :=
  ⟨fun U _ => isOpen_constant_predicate (y ∈ U)⟩

/-- The product topology, given by open rectangle neighbourhoods. -/
@[instance_reducible]
def productTopology (tX : TopologicalSpace X) (tY : TopologicalSpace Y) :
    TopologicalSpace (X × Y) where
  IsOpen S := ∀ p ∈ S, ∃ U : Set X, ∃ V : Set Y,
    tX.IsOpen U ∧ tY.IsOpen V ∧ p.1 ∈ U ∧ p.2 ∈ V ∧ U ×ˢ V ⊆ S
  isOpen_univ := by
    intro p _
    exact ⟨univ, univ, tX.isOpen_univ, tY.isOpen_univ,
      mem_univ p.1, mem_univ p.2, fun _ _ => trivial⟩
  isOpen_inter := by
    intro S T hS hT p hp
    obtain ⟨U, V, hU, hV, hpU, hpV, hUV⟩ := hS p hp.1
    obtain ⟨U', V', hU', hV', hpU', hpV', hUV'⟩ := hT p hp.2
    refine ⟨U ∩ U', V ∩ V', tX.isOpen_inter _ _ hU hU',
      tY.isOpen_inter _ _ hV hV', ⟨hpU, hpU'⟩, ⟨hpV, hpV'⟩, ?_⟩
    intro q hq
    exact ⟨hUV ⟨hq.1.1, hq.2.1⟩, hUV' ⟨hq.1.2, hq.2.2⟩⟩
  isOpen_sUnion := by
    intro T hT p hp
    obtain ⟨S, hST, hpS⟩ := hp
    obtain ⟨U, V, hU, hV, hpU, hpV, hUV⟩ := hT S hST p hpS
    exact ⟨U, V, hU, hV, hpU, hpV, fun q hq => ⟨S, hST, hUV hq⟩⟩

local instance instProductTopology [tX : TopologicalSpace X] [tY : TopologicalSpace Y] :
    TopologicalSpace (X × Y) := productTopology tX tY

variable [tX : TopologicalSpace X] [tY : TopologicalSpace Y] [tZ : TopologicalSpace Z]

/-- The open-rectangle characterization of the actual product topology. -/
theorem product_isOpen_iff (S : Set (X × Y)) :
    IsOpen S ↔ ∀ p ∈ S, ∃ U : Set X, ∃ V : Set Y,
      IsOpen U ∧ IsOpen V ∧ p.1 ∈ U ∧ p.2 ∈ V ∧ U ×ˢ V ⊆ S := Iff.rfl

/-- Open rectangles are open in the product. -/
theorem isOpen_product {U : Set X} {V : Set Y} (hU : IsOpen U) (hV : IsOpen V) :
    IsOpen (U ×ˢ V) := by
  intro p hp
  exact ⟨U, V, hU, hV, hp.1, hp.2, fun _ h => h⟩

/-- The first coordinate projection is continuous. -/
theorem continuous_product_fst : Continuous (Prod.fst : X × Y → X) := by
  refine ⟨?_⟩
  intro U hU p hp
  exact ⟨U, univ, hU, isOpen_univ, hp, trivial, fun _ h => h.1⟩

/-- The second coordinate projection is continuous. -/
theorem continuous_product_snd : Continuous (Prod.snd : X × Y → Y) := by
  refine ⟨?_⟩
  intro V hV p hp
  exact ⟨univ, V, isOpen_univ, hV, trivial, hp, fun _ h => h.2⟩

/-- The pairing of continuous maps is continuous. -/
theorem continuous_product_pair (f : Z → X) (g : Z → Y)
    (hf : Continuous f) (hg : Continuous g) : Continuous (fun z => (f z, g z)) := by
  refine ⟨?_⟩
  intro S hS
  apply isOpen_of_open_neighborhoods
  intro z hz
  obtain ⟨U, V, hU, hV, hzU, hzV, hUV⟩ := hS (f z, g z) hz
  refine ⟨f ⁻¹' U ∩ g ⁻¹' V,
    (hf.isOpen_preimage U hU).inter (hg.isOpen_preimage V hV), ⟨hzU, hzV⟩, ?_⟩
  intro z' hz'
  exact hUV hz'

/-- Lee's binary product characteristic property for an arbitrary given map. -/
theorem product_continuous_iff (f : Z → X × Y) :
    Continuous f ↔ Continuous (Prod.fst ∘ f) ∧ Continuous (Prod.snd ∘ f) := by
  constructor
  · intro hf
    exact ⟨continuous_product_fst.comp hf, continuous_product_snd.comp hf⟩
  · rintro ⟨hf, hg⟩
    exact continuous_product_pair (Prod.fst ∘ f) (Prod.snd ∘ f) hf hg

/-- The characteristic property determines the product topology uniquely.
It suffices to test all source topologies on the product carrier itself. -/
theorem productTopology_unique (t : TopologicalSpace (X × Y))
    (h : ∀ (tW : TopologicalSpace (X × Y)) (f : X × Y → X × Y),
      @Continuous _ _ tW t f ↔
        @Continuous _ _ tW tX (Prod.fst ∘ f) ∧
        @Continuous _ _ tW tY (Prod.snd ∘ f)) : t = productTopology tX tY := by
  apply topology_eq_of_continuous_id
  · apply (product_continuous_iff id).2
    exact (h t id).1 ⟨fun _ hU => hU⟩
  · exact (h (productTopology tX tY) id).2
      ⟨continuous_product_fst, continuous_product_snd⟩

/-- Bundled first projection. -/
def productFst : C(X × Y, X) := ⟨Prod.fst, continuous_product_fst⟩

/-- Bundled second projection. -/
def productSnd : C(X × Y, Y) := ⟨Prod.snd, continuous_product_snd⟩

/-- Bundled pairing, defined by its actual coordinate functions. -/
def productPair (f : C(Z, X)) (g : C(Z, Y)) : C(Z, X × Y) :=
  ⟨fun z => (f z, g z), continuous_product_pair f g f.continuous g.continuous⟩

@[simp] theorem productPair_apply (f : C(Z, X)) (g : C(Z, Y)) (z : Z) :
    productPair f g z = (f z, g z) := rfl

@[simp] theorem productFst_comp_pair (f : C(Z, X)) (g : C(Z, Y)) :
    productFst.comp (productPair f g) = f := by
  apply ContinuousMap.ext
  intro z
  rfl

@[simp] theorem productSnd_comp_pair (f : C(Z, X)) (g : C(Z, Y)) :
    productSnd.comp (productPair f g) = g := by
  apply ContinuousMap.ext
  intro z
  rfl

/-- The product universal property as an actual equivalence of continuous-map types. -/
def productContinuousMapEquiv : C(Z, X × Y) ≃ C(Z, X) × C(Z, Y) where
  toFun f := (productFst.comp f, productSnd.comp f)
  invFun fg := productPair fg.1 fg.2
  left_inv f := by
    apply ContinuousMap.ext
    intro z
    rfl
  right_inv fg := by
    apply Prod.ext
    · exact productFst_comp_pair fg.1 fg.2
    · exact productSnd_comp_pair fg.1 fg.2

/-- The coordinate equations determine the continuous pairing uniquely. -/
theorem productPair_unique (f : C(Z, X)) (g : C(Z, Y)) (h : C(Z, X × Y))
    (hf : productFst.comp h = f) (hg : productSnd.comp h = g) : h = productPair f g := by
  apply ContinuousMap.ext
  intro z
  apply Prod.ext
  · exact congrArg (fun k : C(Z, X) => k z) hf
  · exact congrArg (fun k : C(Z, Y) => k z) hg

/-- Projection onto the first factor is an open map, without assuming the other
factor is inhabited. The image membership supplies the needed point. -/
theorem isOpenMap_product_fst : IsOpenMap (Prod.fst : X × Y → X) := by
  intro S hS
  apply isOpen_of_open_neighborhoods
  rintro x ⟨p, hp, rfl⟩
  obtain ⟨U, V, hU, hV, hpU, hpV, hUV⟩ := hS p hp
  exact ⟨U, hU, hpU, fun x hx => ⟨(x, p.2), hUV ⟨hx, hpV⟩, rfl⟩⟩

/-- Projection onto the second factor is open, including empty-factor cases. -/
theorem isOpenMap_product_snd : IsOpenMap (Prod.snd : X × Y → Y) := by
  intro S hS
  apply isOpen_of_open_neighborhoods
  rintro y ⟨p, hp, rfl⟩
  obtain ⟨U, V, hU, hV, hpU, hpV, hUV⟩ := hS p hp
  exact ⟨V, hV, hpV, fun y hy => ⟨(p.1, y), hUV ⟨hpU, hy⟩, rfl⟩⟩

/-- Swapping the two factors is an explicit homeomorphism. -/
def productSwap : X × Y ≃ₜ Y × X where
  toFun p := (p.2, p.1)
  invFun p := (p.2, p.1)
  left_inv _ := rfl
  right_inv _ := rfl
  continuous_toFun := continuous_product_pair _ _ continuous_product_snd continuous_product_fst
  continuous_invFun := continuous_product_pair _ _ continuous_product_snd continuous_product_fst

@[simp] theorem productSwap_apply (p : X × Y) : productSwap p = (p.2, p.1) := rfl

/-- The two parenthesizations of a triple product are explicitly homeomorphic. -/
def productAssoc : (X × Y) × Z ≃ₜ X × (Y × Z) where
  toFun p := (p.1.1, (p.1.2, p.2))
  invFun p := ((p.1, p.2.1), p.2.2)
  left_inv _ := rfl
  right_inv _ := rfl
  continuous_toFun := continuous_product_pair _ _
    (continuous_product_fst.comp continuous_product_fst)
    (continuous_product_pair _ _
      (continuous_product_snd.comp continuous_product_fst) continuous_product_snd)
  continuous_invFun := continuous_product_pair _ _
    (continuous_product_pair _ _ continuous_product_fst
      (continuous_product_fst.comp continuous_product_snd))
    (continuous_product_snd.comp continuous_product_snd)

@[simp] theorem productAssoc_apply (p : (X × Y) × Z) :
    productAssoc p = (p.1.1, (p.1.2, p.2)) := rfl

section Maps

variable {X' : Type u'} {Y' : Type v'} [TopologicalSpace X'] [TopologicalSpace Y']

/-- A product of two continuous maps is a continuous map. -/
def productMap (f : C(X, X')) (g : C(Y, Y')) : C(X × Y, X' × Y') :=
  productPair (f.comp productFst) (g.comp productSnd)

@[simp] theorem productMap_apply (f : C(X, X')) (g : C(Y, Y')) (p : X × Y) :
    productMap f g p = (f p.1, g p.2) := rfl

/-- A product of two supplied homeomorphisms is a homeomorphism. -/
def productHomeomorph (e : X ≃ₜ X') (f : Y ≃ₜ Y') : X × Y ≃ₜ X' × Y' where
  toFun p := (e p.1, f p.2)
  invFun p := (e.symm p.1, f.symm p.2)
  left_inv p := Prod.ext (e.symm_apply_apply p.1) (f.symm_apply_apply p.2)
  right_inv p := Prod.ext (e.apply_symm_apply p.1) (f.apply_symm_apply p.2)
  continuous_toFun := continuous_product_pair _ _
    (e.continuous.comp continuous_product_fst) (f.continuous.comp continuous_product_snd)
  continuous_invFun := continuous_product_pair _ _
    (e.symm.continuous.comp continuous_product_fst) (f.symm.continuous.comp continuous_product_snd)

@[simp] theorem productHomeomorph_apply (e : X ≃ₜ X') (f : Y ≃ₜ Y') (p : X × Y) :
    productHomeomorph e f p = (e p.1, f p.2) := rfl

end Maps

end Lee.Topology.ChoiceFree
end -- Close the original anonymous public section.
end LeeChoiceFreePart11

/-! Part 12: Lee.Topology.ChoiceFreeCoproduct
Source SHA256: 23456427d564c2784172e6e1048826d9e40cfbff9fcc5d8544cc8ba76e43fa1f
-/
section LeeChoiceFreePart12








/-!
# Choice-free topological disjoint unions

The carrier is the native dependent sum `Sigma X`. A set is open exactly when
its preimage under every component injection is open. The construction permits
arbitrary index types and empty components, without selecting points or indices.

This gives Lee ITM Exercise 3.40 and the whole characteristic-property and
uniqueness statement 3.41. It also proves 3.42(a), open component injections,
their exact induced topologies, and explicit homeomorphisms onto clopen fibres.
Closed-map preservation is proved for decidable indices and, without supplying
decision data, for native finite or countable index types. The unrestricted arbitrary-index
closed-map clause is not claimed. No gluing-existence principle is assumed.
-/

@[expose] public section

namespace Lee.Topology.ChoiceFree

open Set

universe u v w v'

variable {ι : Type u} {X : ι → Type v} {Y : Type w}

/-- The topology of the actual dependent sum, tested on every component. -/
@[instance_reducible]
def coproductTopology (tX : ∀ i, TopologicalSpace (X i)) : TopologicalSpace (Sigma X) where
  IsOpen U := ∀ i, (tX i).IsOpen (Sigma.mk i ⁻¹' U)
  isOpen_univ := fun i => (tX i).isOpen_univ
  isOpen_inter _ _ hU hV := fun i => (tX i).isOpen_inter _ _ (hU i) (hV i)
  isOpen_sUnion T hT := fun i =>
    (coinducedTopology (Sigma.mk i) (tX i)).isOpen_sUnion T (fun U hU => hT U hU i)

local instance instCoproductTopology [tX : ∀ i, TopologicalSpace (X i)] :
    TopologicalSpace (Sigma X) := coproductTopology tX

local instance instCoproductSubspace {A : Type*} [TopologicalSpace A] (S : Set A) :
    TopologicalSpace S := subspaceTopology S

variable [tX : ∀ i, TopologicalSpace (X i)] [tY : TopologicalSpace Y]

/-- The componentwise open-set characterization of the disjoint union. -/
theorem coproduct_isOpen_iff (U : Set (Sigma X)) :
    IsOpen U ↔ ∀ i, IsOpen (Sigma.mk i ⁻¹' U) := Iff.rfl

/-- Lee's componentwise characterization of closed subsets. -/
theorem coproduct_isClosed_iff (S : Set (Sigma X)) :
    IsClosed S ↔ ∀ i, IsClosed (Sigma.mk i ⁻¹' S) := by
  constructor
  · intro h i
    exact ⟨h.isOpen_compl i⟩
  · intro h
    exact ⟨fun i => (h i).isOpen_compl⟩

/-- Every component injection is continuous. -/
theorem continuous_coproduct_mk (i : ι) : Continuous (Sigma.mk i : X i → Sigma X) :=
  ⟨fun _U hU => hU i⟩

/-- The full characteristic property, for arbitrary families and codomains. -/
theorem coproduct_continuous_iff (f : Sigma X → Y) :
    Continuous f ↔ ∀ i, Continuous (fun x : X i => f ⟨i, x⟩) := by
  constructor
  · intro hf i
    exact hf.comp (continuous_coproduct_mk i)
  · intro hf
    exact ⟨fun U hU i => (hf i).isOpen_preimage U hU⟩

/-- The disjoint union topology is uniquely characterized by continuity on
components. Testing targets on the same carrier suffices. -/
theorem coproductTopology_unique (t : TopologicalSpace (Sigma X))
    (h : ∀ (tZ : TopologicalSpace (Sigma X)) (f : Sigma X → Sigma X),
      @Continuous _ _ t tZ f ↔
        ∀ i, @Continuous _ _ (tX i) tZ (fun x => f ⟨i, x⟩)) :
    t = coproductTopology tX := by
  apply topology_eq_of_continuous_id
  · exact (h (coproductTopology tX) id).2 continuous_coproduct_mk
  · apply (coproduct_continuous_iff id).2
    exact (h t id).1 ⟨fun _ hU => hU⟩

/-- A bundled component injection. -/
def coproductInclusion (i : ι) : C(X i, Sigma X) :=
  ⟨Sigma.mk i, continuous_coproduct_mk i⟩

@[simp] theorem coproductInclusion_apply (i : ι) (x : X i) :
    coproductInclusion i x = ⟨i, x⟩ := rfl

/-- The map defined by an actual family of continuous component maps. -/
def coproductDesc (f : ∀ i, C(X i, Y)) : C(Sigma X, Y) :=
  ⟨fun p => f p.1 p.2, (coproduct_continuous_iff _).2 (fun i => (f i).continuous)⟩

@[simp] theorem coproductDesc_apply (f : ∀ i, C(X i, Y)) (i : ι) (x : X i) :
    coproductDesc f ⟨i, x⟩ = f i x := rfl

@[simp] theorem coproductDesc_comp_inclusion (f : ∀ i, C(X i, Y)) (i : ι) :
    (coproductDesc f).comp (coproductInclusion i) = f i := by
  apply ContinuousMap.ext
  intro x
  rfl

/-- Component restrictions determine a continuous map from the sum uniquely. -/
theorem coproductDesc_unique (f : ∀ i, C(X i, Y)) (g : C(Sigma X, Y))
    (h : ∀ i, g.comp (coproductInclusion i) = f i) : g = coproductDesc f := by
  apply ContinuousMap.ext
  rintro ⟨i, x⟩
  exact congrArg (fun k : C(X i, Y) => k x) (h i)

/-- The coproduct universal property as an actual equivalence of map types. -/
def coproductContinuousMapEquiv : C(Sigma X, Y) ≃ (∀ i, C(X i, Y)) where
  toFun f i := f.comp (coproductInclusion i)
  invFun := coproductDesc
  left_inv f := by
    apply ContinuousMap.ext
    rintro ⟨i, x⟩
    rfl
  right_inv f := by
    funext i
    exact coproductDesc_comp_inclusion f i

/-- Explicit existence and uniqueness, with the supplied family retained. -/
theorem existsUnique_coproductDesc (f : ∀ i, C(X i, Y)) :
    ∃! g : C(Sigma X, Y), ∀ i, g.comp (coproductInclusion i) = f i := by
  exact ⟨coproductDesc f, coproductDesc_comp_inclusion f,
    fun g hg => coproductDesc_unique f g hg⟩

/-- Every component injection is an open map; no index equality is decided. -/
theorem isOpenMap_coproduct_mk (i : ι) : IsOpenMap (Sigma.mk i : X i → Sigma X) := by
  intro U hU j
  apply isOpen_of_open_neighborhoods
  rintro x ⟨y, hy, heq⟩
  have hij : i = j := congrArg Sigma.fst heq
  cases hij
  have hyx : y = x := sigma_mk_injective heq
  cases hyx
  exact ⟨U, hU, hy, fun z hz => ⟨z, hz, rfl⟩⟩

/-- The exact initial-topology equality for the component inclusion. This is
the embedding property with the usual native `TopologicalSpace` carriers. -/
theorem coproduct_inclusion_induced (i : ι) :
    tX i = inducedTopology (Sigma.mk i) (coproductTopology tX) := by
  apply TopologicalSpace.ext
  funext U
  apply propext
  constructor
  · intro hU
    refine ⟨Sigma.mk i '' U, isOpenMap_coproduct_mk i U hU, ?_⟩
    apply Set.ext
    intro x
    constructor
    · rintro ⟨y, hy, heq⟩
      exact sigma_mk_injective heq ▸ hy
    · intro hx
      exact ⟨x, hx, rfl⟩
  · rintro ⟨V, hV, rfl⟩
    exact hV i

/-- The actual fibre of the component-index function. -/
def coproductFiber (i : ι) : Set (Sigma X) := {p | p.1 = i}

omit tX in
/-- The index fibre is exactly the range of its canonical injection. -/
theorem coproductFiber_eq_range (i : ι) :
    coproductFiber (X := X) i = Set.range (Sigma.mk i) := by
  apply Set.ext
  rintro ⟨j, x⟩
  constructor
  · intro h
    change j = i at h
    cases h
    exact ⟨x, rfl⟩
  · rintro ⟨y, heq⟩
    exact (congrArg Sigma.fst heq).symm

/-- Each entire component fibre is open, for an arbitrary index type. -/
theorem isOpen_coproductFiber (i : ι) : IsOpen (coproductFiber (X := X) i) := by
  intro j
  exact isOpen_constant_predicate (j = i)

/-- Each entire component fibre is closed, again without deciding equality. -/
theorem isClosed_coproductFiber (i : ι) : IsClosed (coproductFiber (X := X) i) := by
  refine ⟨?_⟩
  intro j
  exact isOpen_constant_predicate (¬ j = i)

/-- Each component is clopen. This does not assert closed-image preservation
for every subset of an arbitrary-index component. -/
theorem isClopen_coproductFiber (i : ι) : IsClopen (coproductFiber (X := X) i) :=
  ⟨isClosed_coproductFiber i, isOpen_coproductFiber i⟩

/-- A component is explicitly homeomorphic to its actual subspace fibre. -/
def coproductFiberHomeomorph (i : ι) :
    X i ≃ₜ coproductFiber (X := X) i where
  toFun x := ⟨⟨i, x⟩, rfl⟩
  invFun p := p.property ▸ p.val.2
  left_inv _ := rfl
  right_inv p := by
    rcases p with ⟨⟨j, x⟩, hj⟩
    change j = i at hj
    cases hj
    rfl
  continuous_toFun := (subspace_continuous_iff _ _).2 (continuous_coproduct_mk i)
  continuous_invFun := by
    refine ⟨?_⟩
    intro U hU
    refine ⟨Sigma.mk i '' U, isOpenMap_coproduct_mk i U hU, ?_⟩
    apply Set.ext
    rintro ⟨⟨j, x⟩, hj⟩
    change j = i at hj
    cases hj
    constructor
    · rintro ⟨y, hy, heq⟩
      exact sigma_mk_injective heq ▸ hy
    · intro hx
      exact ⟨x, hx, rfl⟩

@[simp] theorem coproductFiberHomeomorph_apply (i : ι) (x : X i) :
    (coproductFiberHomeomorph i x).val = ⟨i, x⟩ := rfl

/-- A component injection preserves closed subsets if its index type has
supplied decidable equality. This is a genuine restricted version of 3.42(b). -/
theorem isClosedMap_coproduct_mk_of_decidable [DecidableEq ι] (i : ι) :
    IsClosedMap (Sigma.mk i : X i → Sigma X) := by
  intro U hU
  apply (coproduct_isClosed_iff _).2
  intro j
  by_cases hij : i = j
  · cases hij
    have heq : Sigma.mk i ⁻¹' (Sigma.mk i '' U) = U := by
      apply Set.ext
      intro x
      constructor
      · rintro ⟨y, hy, heq⟩
        exact sigma_mk_injective heq ▸ hy
      · intro hx
        exact ⟨x, hx, rfl⟩
    exact heq.symm ▸ hU
  · refine ⟨?_⟩
    apply isOpen_of_open_neighborhoods
    intro x _
    refine ⟨univ, isOpen_univ, mem_univ x, ?_⟩
    rintro y _ ⟨z, _, heq⟩
    exact hij (congrArg Sigma.fst heq)

/-- Every component injection of a finite disjoint union is a closed map.
Only native finiteness is assumed; decision data is eliminated inside Prop. -/
theorem isClosedMap_coproduct_mk_of_finite [Finite ι] (i : ι) :
    IsClosedMap (Sigma.mk i : X i → Sigma X) := by
  cases Finite.nonempty_decidableEq ι with
  | intro d =>
    let : DecidableEq ι := d
    exact isClosedMap_coproduct_mk_of_decidable i

/-- Closed-image preservation also holds for every native countable index type.
An existential injection into the naturals is used only while proving Prop. -/
theorem isClosedMap_coproduct_mk_of_countable [Countable ι] (i : ι) :
    IsClosedMap (Sigma.mk i : X i → Sigma X) := by
  obtain ⟨f, hf⟩ := Countable.exists_injective_nat ι
  let : DecidableEq ι := fun i j =>
    if h : f i = f j then isTrue (hf h)
    else isFalse (fun e => h (congrArg f e))
  exact isClosedMap_coproduct_mk_of_decidable i

section Maps

variable {X' : ι → Type v'} [tX' : ∀ i, TopologicalSpace (X' i)]

/-- The disjoint union of an actual family of continuous maps. -/
def coproductMap (f : ∀ i, C(X i, X' i)) : C(Sigma X, Sigma X') :=
  coproductDesc (fun i => (coproductInclusion i).comp (f i))

@[simp] theorem coproductMap_apply (f : ∀ i, C(X i, X' i)) (i : ι) (x : X i) :
    coproductMap f ⟨i, x⟩ = ⟨i, f i x⟩ := rfl

/-- Supplied component homeomorphisms induce a homeomorphism of disjoint unions. -/
def coproductHomeomorph (e : ∀ i, X i ≃ₜ X' i) : Sigma X ≃ₜ Sigma X' where
  toFun p := ⟨p.1, e p.1 p.2⟩
  invFun p := ⟨p.1, (e p.1).symm p.2⟩
  left_inv p := congrArg (Sigma.mk p.1) ((e p.1).symm_apply_apply p.2)
  right_inv p := congrArg (Sigma.mk p.1) ((e p.1).apply_symm_apply p.2)
  continuous_toFun := (coproduct_continuous_iff _).2
    (fun i => (continuous_coproduct_mk i).comp (e i).continuous)
  continuous_invFun := (coproduct_continuous_iff _).2
    (fun i => (continuous_coproduct_mk i).comp (e i).symm.continuous)

@[simp] theorem coproductHomeomorph_apply (e : ∀ i, X i ≃ₜ X' i) (i : ι) (x : X i) :
    coproductHomeomorph e ⟨i, x⟩ = ⟨i, e i x⟩ := rfl

end Maps

end Lee.Topology.ChoiceFree
end -- Close the original anonymous public section.
end LeeChoiceFreePart12

/-! Part 13: Lee.Topology.ChoiceFreeProductSubspace
Source SHA256: f2d7611ff092a18981e5b171c72df791dd68ad86b9d6f701f08dd426bf16b584
-/
section LeeChoiceFreePart13





/-!
# Products, slices, and subspaces without Choice

The product and subtype carriers are the native Lean types. Their topologies are
the explicit Choice-free structures, with no change to global Mathlib instances.
The slice constructions use a supplied point of the other factor, exactly as
in Lee ITM 3.31(b); no basepoint is selected from a nonemptiness proposition.

The product-of-subspaces homeomorphism is the canonical carrier identification
in the binary case of Lee ITM 3.31(e). The embedding property is stated by its
actual induced-topology equality and by a homeomorphism onto the subspace image.
-/

@[expose] public section

namespace Lee.Topology.ChoiceFree

open Set

universe u v

local instance instProductSubspaceProduct {A B : Type*}
    [tA : TopologicalSpace A] [tB : TopologicalSpace B] : TopologicalSpace (A × B) :=
  productTopology tA tB

local instance instProductSubspaceSubtype {A : Type*} [TopologicalSpace A]
    (S : Set A) : TopologicalSpace S := subspaceTopology S

variable {X : Type u} {Y : Type v} [tX : TopologicalSpace X] [tY : TopologicalSpace Y]

/-- Fixing the second coordinate gives a continuous slice inclusion. -/
def productLeftSection (y : Y) : C(X, X × Y) :=
  ⟨fun x => (x, y), continuous_product_pair _ _ ⟨fun _ h => h⟩ (continuous_constant y)⟩

/-- Fixing the first coordinate gives a continuous slice inclusion. -/
def productRightSection (x : X) : C(Y, X × Y) :=
  ⟨fun y => (x, y), continuous_product_pair _ _ (continuous_constant x) ⟨fun _ h => h⟩⟩

@[simp] theorem productLeftSection_apply (y : Y) (x : X) :
    productLeftSection y x = (x, y) := rfl

@[simp] theorem productRightSection_apply (x : X) (y : Y) :
    productRightSection x y = (x, y) := rfl

/-- A slice inclusion is injective by its first-coordinate left inverse. -/
theorem productLeftSection_injective (y : Y) :
    Function.Injective (productLeftSection (X := X) y) :=
  fun _ _ h => congrArg Prod.fst h

/-- The other slice inclusion is injective by its second-coordinate left inverse. -/
theorem productRightSection_injective (x : X) :
    Function.Injective (productRightSection (Y := Y) x) :=
  fun _ _ h => congrArg Prod.snd h

/-- The topology induced on a left slice is exactly the original factor topology. -/
theorem productLeftSection_induced (y : Y) :
    tX = inducedTopology (fun x : X => (x, y)) (productTopology tX tY) := by
  apply TopologicalSpace.ext
  funext U
  apply propext
  constructor
  · intro hU
    refine ⟨U ×ˢ univ, isOpen_product hU isOpen_univ, ?_⟩
    apply Set.ext
    intro x
    exact ⟨fun h => h.1, fun h => ⟨h, trivial⟩⟩
  · rintro ⟨V, hV, rfl⟩
    exact (productLeftSection y).continuous.isOpen_preimage V hV

/-- The analogous exact induced-topology equality for a right slice. -/
theorem productRightSection_induced (x : X) :
    tY = inducedTopology (fun y : Y => (x, y)) (productTopology tX tY) := by
  apply TopologicalSpace.ext
  funext U
  apply propext
  constructor
  · intro hU
    refine ⟨univ ×ˢ U, isOpen_product isOpen_univ hU, ?_⟩
    apply Set.ext
    intro y
    exact ⟨fun h => h.2, fun h => ⟨trivial, h⟩⟩
  · rintro ⟨V, hV, rfl⟩
    exact (productRightSection x).continuous.isOpen_preimage V hV

/-- A factor is explicitly homeomorphic to its slice as an actual subspace. -/
def productLeftSliceHomeomorph (y : Y) :
    @Homeomorph X {p : X × Y // p.2 = y} tX
      (@subspaceTopology (X × Y) (productTopology tX tY) {p | p.2 = y}) where
  toFun x := ⟨(x, y), rfl⟩
  invFun p := p.val.1
  left_inv _ := rfl
  right_inv p := by
    apply Subtype.ext
    exact Prod.ext rfl p.property.symm
  continuous_toFun := by
    apply (subspace_continuous_iff {p : X × Y | p.2 = y}
      (fun x : X => ⟨(x, y), rfl⟩)).2
    exact (productLeftSection y).continuous
  continuous_invFun := continuous_product_fst.comp
    (subspaceInclusion {p : X × Y | p.2 = y}).continuous

/-- The corresponding explicit identification of a right slice. -/
def productRightSliceHomeomorph (x : X) :
    @Homeomorph Y {p : X × Y // p.1 = x} tY
      (@subspaceTopology (X × Y) (productTopology tX tY) {p | p.1 = x}) where
  toFun y := ⟨(x, y), rfl⟩
  invFun p := p.val.2
  left_inv _ := rfl
  right_inv p := by
    apply Subtype.ext
    exact Prod.ext p.property.symm rfl
  continuous_toFun := by
    apply (subspace_continuous_iff {p : X × Y | p.1 = x}
      (fun y : Y => ⟨(x, y), rfl⟩)).2
    exact (productRightSection x).continuous
  continuous_invFun := continuous_product_snd.comp
    (subspaceInclusion {p : X × Y | p.1 = x}).continuous

@[simp] theorem productLeftSliceHomeomorph_apply (y : Y) (x : X) :
    (productLeftSliceHomeomorph y x).val = (x, y) := rfl

@[simp] theorem productRightSliceHomeomorph_apply (x : X) (y : Y) :
    (productRightSliceHomeomorph x y).val = (x, y) := rfl

/-- The actual product of two subspaces carries the subspace topology from the
ambient product, under the canonical identification of the subtype carriers. -/
def productSubspaceHomeomorph (S : Set X) (T : Set Y) :
    @Homeomorph (S × T) (S ×ˢ T)
      (productTopology (subspaceTopology S) (subspaceTopology T))
      (@subspaceTopology (X × Y) (productTopology tX tY) (S ×ˢ T)) where
  toFun p := ⟨(p.1.val, p.2.val), p.1.property, p.2.property⟩
  invFun p := (⟨p.val.1, p.property.1⟩, ⟨p.val.2, p.property.2⟩)
  left_inv _ := rfl
  right_inv _ := rfl
  continuous_toFun := by
    apply (subspace_continuous_iff (S ×ˢ T) _).2
    exact continuous_product_pair _ _
      ((subspaceInclusion S).continuous.comp continuous_product_fst)
      ((subspaceInclusion T).continuous.comp continuous_product_snd)
  continuous_invFun := by
    apply (product_continuous_iff _).2
    constructor
    · apply (subspace_continuous_iff S _).2
      exact continuous_product_fst.comp (subspaceInclusion (S ×ˢ T)).continuous
    · apply (subspace_continuous_iff T _).2
      exact continuous_product_snd.comp (subspaceInclusion (S ×ˢ T)).continuous

@[simp] theorem productSubspaceHomeomorph_apply (S : Set X) (T : Set Y) (p : S × T) :
    (productSubspaceHomeomorph S T p).val = (p.1.val, p.2.val) := rfl

end Lee.Topology.ChoiceFree
end -- Close the original anonymous public section.
end LeeChoiceFreePart13

/-! Part 14: Lee.Topology.ChoiceFreeDiscreteProduct
Source SHA256: 82bf6ec7077996d98a2211c40a12615ecf542226623293862e47034fe165bcbb
-/
section LeeChoiceFreePart14




/-!
# A product with a discrete space as a topological disjoint union

This is Lee ITM Exercise 3.45 on the actual Cartesian and Sigma carriers.
Discreteness is expressed by its defining open-set property, or supplied by an
explicit discrete `TopologicalSpace`. No decidable equality on the index type
is assumed. The maps are the evident coordinate rearrangements.
-/

@[expose] public section

namespace Lee.Topology.ChoiceFree

open Set

universe u v

variable {ι : Type u} {X : Type v}

/-- The discrete topology with direct, Choice-free topology proofs. -/
@[instance_reducible]
def discreteTopologyOn (A : Type*) : TopologicalSpace A where
  IsOpen _ := True
  isOpen_univ := trivial
  isOpen_inter _ _ _ _ := trivial
  isOpen_sUnion _ _ := trivial

/-- Every set is open in the explicitly constructed discrete topology. -/
theorem isOpen_discreteTopologyOn (A : Type*) (U : Set A) :
    @IsOpen A (discreteTopologyOn A) U := trivial

/-- The all-sets-open property uniquely determines the discrete topology. -/
theorem discreteTopologyOn_unique (t : TopologicalSpace ι)
    (h : ∀ U : Set ι, t.IsOpen U) : t = discreteTopologyOn ι := by
  apply TopologicalSpace.ext
  funext U
  apply propext
  exact ⟨fun _ => trivial, fun _ => h U⟩

local instance instDiscreteProduct {A B : Type*}
    [tA : TopologicalSpace A] [tB : TopologicalSpace B] : TopologicalSpace (A × B) :=
  productTopology tA tB

local instance instDiscreteCoproduct {I : Type*} {F : I → Type*}
    [tF : ∀ i, TopologicalSpace (F i)] : TopologicalSpace (Sigma F) :=
  coproductTopology tF

variable [tι : TopologicalSpace ι] [tX : TopologicalSpace X]

/-- A product with any given discrete space is canonically homeomorphic to the
disjoint union of its constant family. This covers arbitrary index types. -/
def constantCoproductProductHomeomorph (hdiscrete : ∀ U : Set ι, IsOpen U) :
    @Homeomorph (Σ _ : ι, X) (X × ι)
      (coproductTopology (fun _ => tX)) (productTopology tX tι) where
  toFun p := (p.2, p.1)
  invFun p := ⟨p.2, p.1⟩
  left_inv _ := rfl
  right_inv _ := rfl
  continuous_toFun := (coproduct_continuous_iff _).2 (fun i =>
    continuous_product_pair _ _ ⟨fun _ h => h⟩ (continuous_constant i))
  continuous_invFun := by
    refine ⟨?_⟩
    intro U hU p hp
    refine ⟨(fun x : X => (⟨p.2, x⟩ : Σ _ : ι, X)) ⁻¹' U,
      {p.2}, hU p.2, hdiscrete {p.2}, hp, rfl, ?_⟩
    rintro ⟨x, i⟩ ⟨hx, hi⟩
    change i = p.2 at hi
    cases hi
    exact hx

@[simp] theorem constantCoproductProductHomeomorph_apply
    (hdiscrete : ∀ U : Set ι, IsOpen U) (i : ι) (x : X) :
    constantCoproductProductHomeomorph hdiscrete ⟨i, x⟩ = (x, i) := rfl

@[simp] theorem constantCoproductProductHomeomorph_symm_apply
    (hdiscrete : ∀ U : Set ι, IsOpen U) (x : X) (i : ι) :
    (constantCoproductProductHomeomorph hdiscrete).symm (x, i) = ⟨i, x⟩ := rfl

omit tι in
/-- The same canonical homeomorphism with the discrete topology explicitly
constructed, so no discreteness proof or decision data is an input. -/
def discreteCoproductProductHomeomorph :
    @Homeomorph (Σ _ : ι, X) (X × ι)
      (coproductTopology (fun _ => tX)) (productTopology tX (discreteTopologyOn ι)) := by
  let : TopologicalSpace ι := discreteTopologyOn ι
  exact constantCoproductProductHomeomorph (fun _ => trivial)

omit tι in
@[simp] theorem discreteCoproductProductHomeomorph_apply (i : ι) (x : X) :
    discreteCoproductProductHomeomorph ⟨i, x⟩ = (x, i) := rfl

end Lee.Topology.ChoiceFree
end -- Close the original anonymous public section.
end LeeChoiceFreePart14

/-! Part 15: Lee.Topology.ChoiceFreeFiniteDescent
Source SHA256: 97cdd1ae5503858437e23f3bc33efc0bbfb2ca33a6e6daeaae8a383847980bdc
-/
section LeeChoiceFreePart15






/-!
# Continuous descent through actual finite quotient targets

The quotient-topology hypothesis is the ordinary open-preimage test on the
given topological spaces. It does not assume the existence or continuity of a
descended map. This formulation avoids the native quotient-map predicate's
incidental dependency on the old coinduced-topology proof fields.

The full characteristic property is proved for that actual open-set definition.
For native finite target types, continuous descent exists uniquely with no
section supplied: the finite witness theorem constructs a section inside Prop.
This is the finite-target case of Lee ITM 3.73 on arbitrary target carriers,
in addition to the earlier full canonical-Quot result. For unrestricted targets,
the data-level construction explicitly takes an actual section; it is not
presented as a proof of unrestricted unique choice.
-/

@[expose] public section

namespace Lee.Topology.ChoiceFree

open Set

universe u v w z

variable {A : Type u} {B : Type v} {C : Type w} {D : Type z}
variable [tA : TopologicalSpace A] [tB : TopologicalSpace B]
variable [tC : TopologicalSpace C] [tD : TopologicalSpace D]

/-- The usual quotient open-set test identifies the actual final topology. -/
theorem topology_eq_coinduced_of_open_test (q : A → B)
    (hopen : ∀ U : Set B, IsOpen U ↔ IsOpen (q ⁻¹' U)) :
    tB = coinducedTopology q tA := by
  apply TopologicalSpace.ext
  funext U
  exact propext (hopen U)

/-- The full characteristic property for the ordinary open-set definition of
a quotient topology. Surjectivity is unnecessary for this implication pair. -/
theorem continuous_quotient_iff_of_open_test (q : A → B)
    (hopen : ∀ U : Set B, IsOpen U ↔ IsOpen (q ⁻¹' U)) (g : B → C) :
    Continuous g ↔ Continuous (g ∘ q) := by
  constructor
  · intro hg
    refine ⟨?_⟩
    intro U hU
    exact (hopen (g ⁻¹' U)).1 (hg.isOpen_preimage U hU)
  · intro hg
    refine ⟨?_⟩
    intro U hU
    exact (hopen (g ⁻¹' U)).2 (hg.isOpen_preimage U hU)

/-- Actual continuous descent from a supplied section. The section itself need
not be continuous: continuity follows from the quotient characteristic property. -/
def continuousDescentOfSection (q : A → B)
    (hopen : ∀ U : Set B, IsOpen U ↔ IsOpen (q ⁻¹' U))
    (s : B → A) (hs : Function.RightInverse s q) (f : C(A, C))
    (hf : ∀ a a', q a = q a' → f a = f a') : C(B, C) :=
  ⟨Lee.Constructive.UniqueChoiceDescent.descentOfSection s f, by
    apply (continuous_quotient_iff_of_open_test q hopen _).2
    have heq :
        Lee.Constructive.UniqueChoiceDescent.descentOfSection s f ∘ q = f := by
      funext a
      exact Lee.Constructive.UniqueChoiceDescent.descentOfSection_comp hs hf a
    rw [heq]
    exact f.continuous⟩

@[simp] theorem continuousDescentOfSection_apply (q : A → B)
    (hopen : ∀ U : Set B, IsOpen U ↔ IsOpen (q ⁻¹' U))
    (s : B → A) (hs : Function.RightInverse s q) (f : C(A, C))
    (hf : ∀ a a', q a = q a' → f a = f a') (b : B) :
    continuousDescentOfSection q hopen s hs f hf b = f (s b) := rfl

/-- The descended continuous map has the required factorization. -/
theorem continuousDescentOfSection_comp (q : A → B)
    (hopen : ∀ U : Set B, IsOpen U ↔ IsOpen (q ⁻¹' U))
    (s : B → A) (hs : Function.RightInverse s q) (f : C(A, C))
    (hf : ∀ a a', q a = q a' → f a = f a') (a : A) :
    continuousDescentOfSection q hopen s hs f hf (q a) = f a :=
  Lee.Constructive.UniqueChoiceDescent.descentOfSection_comp hs hf a

/-- Surjectivity proves uniqueness of continuous descent on arbitrary carriers. -/
theorem continuousDescent_unique (q : A → B) (hq : Function.Surjective q)
    (f : C(A, C)) (g h : C(B, C))
    (hg : ∀ a, g (q a) = f a) (hh : ∀ a, h (q a) = f a) : g = h := by
  apply ContinuousMap.ext
  intro b
  exact congrArg (fun k : B → C => k b)
    (Lee.Constructive.UniqueChoiceDescent.descent_unique hq hg hh)

/-- The result is independent of which supplied section computes it. -/
theorem continuousDescentOfSection_independent (q : A → B)
    (hopen : ∀ U : Set B, IsOpen U ↔ IsOpen (q ⁻¹' U))
    (s t : B → A) (hs : Function.RightInverse s q) (ht : Function.RightInverse t q)
    (f : C(A, C)) (hf : ∀ a a', q a = q a' → f a = f a') :
    continuousDescentOfSection q hopen s hs f hf =
      continuousDescentOfSection q hopen t ht f hf := by
  apply continuousDescent_unique q (fun b => ⟨s b, hs b⟩) f
  · exact continuousDescentOfSection_comp q hopen s hs f hf
  · exact continuousDescentOfSection_comp q hopen t ht f hf

/-- Lee's passing-to-the-quotient theorem for every native finite target type.
The input is an arbitrary given surjection and the usual quotient open-set test. -/
theorem existsUnique_continuousDescent_finite [Finite B] (q : A → B)
    (hq : Function.Surjective q)
    (hopen : ∀ U : Set B, IsOpen U ↔ IsOpen (q ⁻¹' U))
    (f : C(A, C)) (hf : ∀ a a', q a = q a' → f a = f a') :
    ∃! g : C(B, C), ∀ a, g (q a) = f a := by
  obtain ⟨g, hg, hgu⟩ :=
    Lee.Constructive.UniqueChoiceDescent.existsUnique_descent_finite hq f hf
  have hgcont : Continuous g := by
    apply (continuous_quotient_iff_of_open_test q hopen g).2
    have heq : g ∘ q = f := funext hg
    rw [heq]
    exact f.continuous
  refine ⟨⟨g, hgcont⟩, hg, ?_⟩
  intro g' hg'
  apply ContinuousMap.ext
  intro b
  exact congrArg (fun k : B → C => k b) (hgu g' hg')

omit tB in
/-- The finite-target theorem on the actual constructed final topology. -/
theorem existsUnique_continuousDescent_finite_coinduced [Finite B] (q : A → B)
    (hq : Function.Surjective q) (f : C(A, C))
    (hf : ∀ a a', q a = q a' → f a = f a') :
    ∃! g : @ContinuousMap B C (coinducedTopology q tA) tC,
      ∀ a, g (q a) = f a := by
  let : TopologicalSpace B := coinducedTopology q tA
  exact existsUnique_continuousDescent_finite q hq (fun _ => Iff.rfl) f hf

end Lee.Topology.ChoiceFree
end -- Close the original anonymous public section.
end LeeChoiceFreePart15

/-! Part 16: Lee.LinearAlgebra.ChoiceFreePermutations
Source SHA256: 0f490be9bd4bc79465d5e06f0372e26cbca03e02b6089658126c4b2ac6836b10
-/
section LeeChoiceFreePart16







/-!
# Constructive finite permutation lists

All permutations of `Fin n` are enumerated by a recursive swap algorithm.
The list is proved complete, without repetitions, and of length `n!`.
No native `Fintype` or `Finset` structure is used: their present transitive
implementation contains classical proofs even in a number of field types.
The permutations themselves are the genuine native `Equiv.Perm` objects.
-/

@[expose] public section
set_option autoImplicit false
namespace Lee.ChoiceFree.Permutations

open Equiv Equiv.Perm List
variable {α : Type*} [DecidableEq α]

def swapFn (a b x : α) : α := if x = a then b else if x = b then a else x

theorem swapFn_left (a b : α) : swapFn a b a = b := by
  rw [swapFn, if_pos rfl]

theorem swapFn_right (a b : α) : swapFn a b b = a := by
  by_cases h : b = a
  · rw [swapFn, if_pos h]
    exact h
  · rw [swapFn, if_neg h, if_pos rfl]

theorem swapFn_other {a b x : α} (ha : x ≠ a) (hb : x ≠ b) : swapFn a b x = x := by
  rw [swapFn, if_neg ha, if_neg hb]

theorem swapFn_involutive (a b : α) : Function.Involutive (swapFn a b) := by
  intro x
  by_cases ha : x = a
  · subst x
    rw [swapFn_left, swapFn_right]
  · by_cases hb : x = b
    · subst x
      rw [swapFn_right, swapFn_left]
    · rw [swapFn_other ha hb, swapFn_other ha hb]

/-- The actual transposition, with directly proved inverse laws. -/
def swap (a b : α) : Equiv.Perm α where
  toFun := swapFn a b
  invFun := swapFn a b
  left_inv := swapFn_involutive a b
  right_inv := swapFn_involutive a b

@[simp] theorem swap_apply_left (a b : α) : swap a b a = b := swapFn_left a b

@[simp] theorem swap_apply_right (a b : α) : swap a b b = a := swapFn_right a b

theorem swap_apply_of_ne_of_ne {a b x : α} (ha : x ≠ a) (hb : x ≠ b) :
    swap a b x = x := swapFn_other ha hb

theorem swap_mul_self (a b : α) : swap a b * swap a b = 1 := by
  apply Equiv.ext
  exact swapFn_involutive a b

/-- Recursive enumeration by inserting the new moved element using a transposition. -/
def permutationList (l : List α) : List (Equiv.Perm α) :=
  List.rec [1] (fun a l ps => ps ++ l.flatMap (fun b => ps.map (fun f => swap a b * f))) l

@[simp] theorem permutationList_nil : permutationList ([] : List α) = [1] := rfl

@[simp] theorem permutationList_cons (a : α) (l : List α) :
    permutationList (a :: l) = permutationList l ++
      l.flatMap (fun b => (permutationList l).map (fun f => swap a b * f)) := rfl

omit [DecidableEq α] in
/-- Cancellation follows directly from the actual inverse of a native permutation. -/
theorem perm_mul_left_cancel {a b c : Equiv.Perm α} (h : a * b = a * c) : b = c := by
  apply Equiv.ext
  intro x
  exact a.injective (congrArg (fun σ : Equiv.Perm α => σ x) h)

/-- Every nonfixed point of a listed permutation occurs in the input list. -/
theorem mem_of_mem_permutationList :
    ∀ {l : List α} {f : Equiv.Perm α}, f ∈ permutationList l →
      ∀ {x : α}, f x ≠ x → x ∈ l := by
  intro l
  induction l with
  | nil =>
    intro f hf x hx
    have he : f = 1 := List.mem_singleton.mp hf
    exact False.elim (hx (he ▸ rfl))
  | cons a l ih =>
    intro f hf x hx
    rcases List.mem_append.mp hf with hfl | hfr
    · exact List.mem_cons_of_mem a (ih hfl hx)
    · obtain ⟨b, hb, hbf⟩ := List.mem_flatMap.mp hfr
      obtain ⟨g, hg, hgf⟩ := List.mem_map.mp hbf
      by_cases hxa : x = a
      · exact List.mem_cons.mpr (Or.inl hxa)
      · by_cases hxb : x = b
        · exact List.mem_cons_of_mem a (hxb ▸ hb)
        · apply List.mem_cons_of_mem a
          apply ih hg
          intro hgx
          apply hx
          rw [← hgf, Perm.mul_apply, hgx, swap_apply_of_ne_of_ne hxa hxb]

/-- The explicit recursive list contains every permutation supported on the list. -/
theorem mem_permutationList {l : List α} {f : Equiv.Perm α}
    (h : ∀ x, f x ≠ x → x ∈ l) : f ∈ permutationList l := by
  induction l generalizing f with
  | nil =>
    have hf : f = 1 := by
      apply Equiv.ext
      intro x
      change f x = x
      by_cases hx : f x = x
      · exact hx
      · exact False.elim (List.not_mem_nil (h x hx))
    exact List.mem_singleton.mpr hf
  | cons a l ih =>
    by_cases hfa : f a = a
    · apply List.mem_append_left
      apply ih
      intro x hx
      rcases List.mem_cons.mp (h x hx) with hxa | hxl
      · exact False.elim (hx (hxa ▸ hfa))
      · exact hxl
    · have hffa : f (f a) ≠ f a := fun he => hfa (f.injective he)
      have hb : f a ∈ l := by
        rcases List.mem_cons.mp (h (f a) hffa) with he | hm
        · exact False.elim (hfa he)
        · exact hm
      have hg : swap a (f a) * f ∈ permutationList l := by
        apply ih
        intro x hx
        by_cases hxa : x = a
        · subst x
          exact False.elim (hx (by simp only [mul_apply, swap_apply_right]))
        · by_cases hfx : f x = x
          · by_cases hxb : x = f a
            · exact hxb ▸ hb
            · exact False.elim (hx (by
                rw [mul_apply, hfx, swap_apply_of_ne_of_ne hxa hxb]))
          · rcases List.mem_cons.mp (h x hfx) with he | hm
            · exact False.elim (hxa he)
            · exact hm
      apply List.mem_append_right
      apply List.mem_flatMap.mpr
      refine ⟨f a, hb, List.mem_map.mpr ?_⟩
      refine ⟨swap a (f a) * f, hg, ?_⟩
      apply Equiv.ext
      intro x
      exact swapFn_involutive a (f a) (f x)

/-- A permutation listed by the swap algorithm fixes every element outside the list. -/
theorem fixes_outside {l : List α} {f : Equiv.Perm α}
    (hf : f ∈ permutationList l) {x : α} (hx : x ∉ l) : f x = x := by
  by_cases he : f x = x
  · exact he
  · exact False.elim (hx (mem_of_mem_permutationList hf he))

/-- The algorithm lists each supported permutation once when the input has no repetitions. -/
theorem nodup_permutationList : ∀ {l : List α}, l.Nodup → (permutationList l).Nodup
  | [], _ => by simp only [permutationList_nil, List.nodup_cons, List.not_mem_nil, List.nodup_nil, not_false_eq_true, and_self]
  | a :: l, hl => by
    have hl' : l.Nodup := hl.of_cons
    have hln' : (permutationList l).Nodup := nodup_permutationList hl'
    have hmeml : ∀ {f : Equiv.Perm α}, f ∈ permutationList l → f a = a :=
      fun hf => fixes_outside hf (List.nodup_cons.mp hl).1
    rw [permutationList_cons, List.nodup_append', List.nodup_flatMap, List.pairwise_iff_getElem]
    refine ⟨hln', ⟨⟨?_, ?_⟩, ?_⟩⟩
    · exact fun _ _ => hln'.map fun _ _ h => perm_mul_left_cancel h
    · intro i j hi hj hij x hx₁ hx₂
      obtain ⟨f, hf, hfx⟩ := List.mem_map.mp hx₁
      obtain ⟨g, hg, hgx⟩ := List.mem_map.mp hx₂
      have hix : x a = l[i] := by
        rw [← hfx, Perm.mul_apply, hmeml hf, swap_apply_left]
      have hjx : x a = l[j] := by
        rw [← hgx, Perm.mul_apply, hmeml hg, swap_apply_left]
      have he : i = j := hl'.getElem_inj_iff.mp (hix.symm.trans hjx)
      exact (_root_.ne_of_lt hij) he
    · intro f hf₁ hf₂
      obtain ⟨x, hx, hx'⟩ := List.mem_flatMap.mp hf₂
      obtain ⟨g, hg, hgf⟩ := List.mem_map.mp hx'
      have hga : g.symm x = a := f.injective (by
        rw [hmeml hf₁, ← hgf]
        simp only [Perm.mul_apply, Equiv.apply_symm_apply, swap_apply_right])
      have hxa : x ≠ g.symm x := fun he =>
        (List.nodup_cons.mp hl).1 (hga ▸ he ▸ hx)
      apply (List.nodup_cons.mp hl).1
      rw [← hga]
      exact mem_of_mem_permutationList hg (by simpa only [Equiv.apply_symm_apply] using hxa)

/-- The number of listed permutations is the factorial of the input length. -/
theorem length_permutationList : ∀ l : List α,
    (permutationList l).length = l.length.factorial
  | [] => rfl
  | a :: l => by
    simp [Nat.factorial_succ, permutationList_cons, length_permutationList,
      Nat.succ_mul, Nat.add_comm]

/-- The explicit list of all permutations of the concrete index type. -/
def finPermList (n : ℕ) : List (Equiv.Perm (Fin n)) := permutationList (List.finRange n)

theorem mem_finPermList (n : ℕ) (σ : Equiv.Perm (Fin n)) : σ ∈ finPermList n :=
  mem_permutationList fun x _ => List.mem_finRange x

theorem finRangeDistinct (n : ℕ) : (List.finRange n).Nodup := by
  induction n with
  | zero => exact List.nodup_nil
  | succ n ih =>
    rw [List.finRange_succ,List.nodup_cons]
    constructor
    · intro h
      obtain ⟨j,_,hj⟩ := List.mem_map.mp h
      exact (Fin.succ_ne_zero j) hj
    · exact List.Nodup.map (Fin.succ_injective n) ih

theorem nodup_finPermList (n : ℕ) : (finPermList n).Nodup :=
  nodup_permutationList (Lee.ChoiceFree.Permutations.finRangeDistinct n)

theorem length_finPermList (n : ℕ) : (finPermList n).length = n.factorial := by
  rw [finPermList, length_permutationList, List.length_finRange]

end Lee.ChoiceFree.Permutations
end -- Close the original anonymous public section.
end LeeChoiceFreePart16

/-! Part 17: Lee.LinearAlgebra.ChoiceFreeSymmetrization
Source SHA256: 675d655f01470ad32c89a3bdf289b43588efcc5773200e36ff8cfa62c3b361e0
-/
section LeeChoiceFreePart17







/-!
# Choice-free symmetrization of native multilinear maps in every degree

The operator averages the explicitly constructed list of all native
permutations of `Fin n`. The list has no repetitions, contains every
permutation, and has length `n!`. No enumeration or projection law is assumed.
The results apply to arbitrary modules over characteristic-zero fields; no
finite-dimensionality of the argument or value space is needed.
-/

@[expose] public section
set_option autoImplicit false
namespace Lee.ChoiceFree.Symmetrization

open Function

/-- Finite lists without repetitions are determined, up to permutation, by membership. -/
theorem list_perm_of_nodup {α : Type*} {l₁ l₂ : List α}
    (h₁ : l₁.Nodup) (h₂ : l₂.Nodup) (hm : ∀ x, x ∈ l₁ ↔ x ∈ l₂) : l₁.Perm l₂ := by
  induction l₁ generalizing l₂ with
  | nil =>
    cases l₂ with
    | nil => exact List.Perm.refl []
    | cons x l => exact False.elim (List.not_mem_nil ((hm x).mpr (List.mem_cons_self ..)))
  | cons a l ih =>
    obtain ⟨pre, post, he⟩ := List.append_of_mem ((hm a).mp (List.mem_cons_self ..))
    subst l₂
    have hp : (pre ++ a :: post).Perm (a :: (pre ++ post)) := List.perm_middle
    have hn : (a :: (pre ++ post)).Nodup := hp.nodup_iff.mp h₂
    have hrest : ∀ x, x ∈ l ↔ x ∈ pre ++ post := by
      intro x
      constructor
      · intro hx
        have hx' := hp.mem_iff.mp ((hm x).mp (List.mem_cons_of_mem a hx))
        rcases List.mem_cons.mp hx' with hxa | hr
        · exact False.elim ((List.nodup_cons.mp h₁).1 (hxa ▸ hx))
        · exact hr
      · intro hx
        have hx' := (hm x).mpr (hp.mem_iff.mpr (List.mem_cons_of_mem a hx))
        rcases List.mem_cons.mp hx' with hxa | hr
        · exact False.elim ((List.nodup_cons.mp hn).1 (hxa ▸ hx))
        · exact hr
    exact ((ih (List.nodup_cons.mp h₁).2 (List.nodup_cons.mp hn).2 hrest).cons a).trans hp.symm

/-- Reindexing a proved complete list uses the supplied equivalence's actual inverse. -/
theorem sum_reindex {G W : Type*} [AddCommMonoid W] (l : List G)
    (hn : l.Nodup) (hc : ∀ g, g ∈ l) (e : G ≃ G) (f : G → W) :
    (l.map (fun g => f (e g))).sum = (l.map f).sum := by
  have hp : (l.map e).Perm l := list_perm_of_nodup (hn.map e.injective) hn (by
    intro x
    constructor
    · intro _
      exact hc x
    · intro _
      exact List.mem_map.mpr ⟨e.symm x, hc _, e.apply_symm_apply x⟩)
  have he := (hp.map f).sum_eq
  simpa only [List.map_map, Function.comp_def] using he

/-- Applying a function pointwise commutes with an explicitly decidable coordinate update. -/
theorem map_update {ι A B : Type*} [DecidableEq ι] (f : A → B)
    (v : ι → A) (i : ι) (x : A) :
    (fun j => f (Function.update v i x j)) =
      Function.update (fun j => f (v j)) i (f x) := by
  funext j
  by_cases hj : j = i
  · subst j
    simp only [Function.update_self]
  · simp only [Function.update_of_ne hj]

variable {R V W U : Type*} [Field R]
  [AddCommGroup V] [Module R V] [AddCommGroup W] [Module R W]
  [AddCommGroup U] [Module R U]

local instance directInv : Inv R := DivisionRing.toDivInvMonoid.toInv

omit [AddCommGroup V] in
/-- Coordinate update commutes with an explicitly given index permutation. -/
theorem update_comp {n : ℕ} [DecidableEq (Fin n)] (v : Fin n → V)
    (σ : Equiv.Perm (Fin n)) (i : Fin n) (x : V) :
    (Function.update v i x) ∘ σ = Function.update (v ∘ σ) (σ.symm i) x := by
  funext j
  by_cases hj : j = σ.symm i
  · subst j
    simp only [Function.comp_apply, Equiv.apply_symm_apply, Function.update_self]
  · have hσj : σ j ≠ i := fun h => hj (σ.injective (h.trans (σ.apply_symm_apply i).symm))
    simp only [Function.comp_apply, Function.update_of_ne hσj, Function.update_of_ne hj]

/-- Reordering arguments as an actual native multilinear map. -/
def reindex {n : ℕ} (σ : Equiv.Perm (Fin n)) (a : MultilinearMap R (fun _ : Fin n => V) W) :
    MultilinearMap R (fun _ : Fin n => V) W where
  toFun v := a (v ∘ σ)
  map_update_add' v i x y := by
    rw [update_comp, update_comp, update_comp, a.map_update_add]
  map_update_smul' v i c x := by
    change a ((Function.update v i (c • x)) ∘ σ) = c • a ((Function.update v i x) ∘ σ)
    rw [update_comp, update_comp, a.map_update_smul]

@[simp] theorem reindex_apply {n : ℕ} (σ : Equiv.Perm (Fin n))
    (a : MultilinearMap R (fun _ : Fin n => V) W) (v : Fin n → V) : reindex σ a v = a (v ∘ σ) := rfl

/-- Invariance under every permutation of the argument list. -/
def IsSymmetric {n : ℕ} (a : MultilinearMap R (fun _ : Fin n => V) W) : Prop :=
  ∀ (σ : Equiv.Perm (Fin n)) (v : Fin n → V), a (v ∘ σ) = a v

/-- The diagonal transposition is the identity permutation. -/
theorem swap_self {n : ℕ} (i : Fin n) : Permutations.swap i i = 1 := by
  apply Equiv.ext
  intro j
  change Permutations.swapFn i i j = j
  by_cases hj : j = i
  · subst j
    exact Permutations.swapFn_left i i
  · exact Permutations.swapFn_other hj hj

/-- The recursive permutation list gives induction by actual transpositions. -/
theorem permutation_induction {α : Type*} [DecidableEq α] (P : Equiv.Perm α → Prop)
    (hone : P 1) (hstep : ∀ i j σ, P σ → P (Permutations.swap i j * σ)) :
    ∀ {l : List α} {σ : Equiv.Perm α}, σ ∈ Permutations.permutationList l → P σ := by
  intro l
  induction l with
  | nil =>
    intro σ hσ
    have he : σ = 1 := List.mem_singleton.mp hσ
    exact he ▸ hone
  | cons i l ih =>
    intro σ hσ
    rcases List.mem_append.mp hσ with hl | hr
    · exact ih hl
    · obtain ⟨j, _, hj⟩ := List.mem_flatMap.mp hr
      obtain ⟨τ, hτ, he⟩ := List.mem_map.mp hj
      exact he ▸ hstep i j τ (ih hτ)

/-- Lee's definition: interchanging any two distinct arguments preserves the value. -/
def IsSwapSymmetric {n : ℕ} (a : MultilinearMap R (fun _ : Fin n => V) W) : Prop :=
  ∀ (i j : Fin n), i ≠ j → ∀ v : Fin n → V, a (v ∘ Permutations.swap i j) = a v

/-- Lee, Exercise 12.13(a,b): swaps and arbitrary permutations give the same condition. -/
theorem isSymmetric_iff_swaps {n : ℕ} (a : MultilinearMap R (fun _ : Fin n => V) W) :
    IsSymmetric a ↔ IsSwapSymmetric a := by
  constructor
  · intro ha i j _ v
    exact ha (Permutations.swap i j) v
  · intro ha σ
    apply permutation_induction (fun τ => ∀ v, a (v ∘ τ) = a v) ?_ ?_
      (Permutations.mem_finPermList n σ)
    · intro v
      rfl
    · intro i j τ hτ v
      by_cases hij : i = j
      · subst j
        rw [swap_self]
        exact hτ v
      · change a ((v ∘ Permutations.swap i j) ∘ τ) = a v
        rw [hτ, ha i j hij v]

/-- The factorial-normalized sum over the proved list of all permutations. -/
def symmetrize {n : ℕ} (a : MultilinearMap R (fun _ : Fin n => V) W) : MultilinearMap R (fun _ : Fin n => V) W :=
  (n.factorial : R)⁻¹ • ((Permutations.finPermList n).map fun σ => reindex σ a).sum

/-- Evaluation of a finite list sum of native multilinear maps. -/
theorem list_sum_apply {n : ℕ} (l : List (MultilinearMap R (fun _ : Fin n => V) W)) (v : Fin n → V) :
    l.sum v = (l.map fun a => a v).sum := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    change a v + l.sum v = a v + (l.map fun b => b v).sum
    rw [ih]

@[simp] theorem symmetrize_apply {n : ℕ} (a : MultilinearMap R (fun _ : Fin n => V) W) (v : Fin n → V) :
    symmetrize a v = (n.factorial : R)⁻¹ •
      ((Permutations.finPermList n).map fun (σ : Equiv.Perm (Fin n)) => a (v ∘ σ)).sum := by
  change (n.factorial : R)⁻¹ • (((Permutations.finPermList n).map fun σ => reindex σ a).sum v) = _
  rw [list_sum_apply, List.map_map]
  rfl

/-- Left multiplication as an equivalence with an explicitly given inverse. -/
def leftMultiply {n : ℕ} (τ : Equiv.Perm (Fin n)) :
    Equiv.Perm (Fin n) ≃ Equiv.Perm (Fin n) where
  toFun σ := τ * σ
  invFun σ := τ⁻¹ * σ
  left_inv σ := by
    apply Equiv.ext
    intro x
    exact τ.left_inv (σ x)
  right_inv σ := by
    apply Equiv.ext
    intro x
    exact τ.right_inv (σ x)

/-- Lee, Proposition 12.14(a), in arbitrary degree. -/
theorem symmetrize_isSymmetric {n : ℕ} (a : MultilinearMap R (fun _ : Fin n => V) W) :
    IsSymmetric (symmetrize a) := by
  intro τ v
  rw [symmetrize_apply, symmetrize_apply]
  apply congrArg (fun z : W => (n.factorial : R)⁻¹ • z)
  exact sum_reindex (Permutations.finPermList n) (Permutations.nodup_finPermList n)
    (Permutations.mem_finPermList n) (leftMultiply τ) (fun (σ : Equiv.Perm (Fin n)) => a (v ∘ σ))

theorem list_sum_add {A M : Type*} [AddCommMonoid M] (l : List A) (f g : A → M) :
    (l.map (fun x => f x + g x)).sum = (l.map f).sum + (l.map g).sum := by
  induction l with
  | nil => exact (add_zero 0).symm
  | cons a l ih =>
    simp only [List.map_cons, List.sum_cons, ih]
    exact add_add_add_comm _ _ _ _

theorem list_sum_smul {A : Type*} (l : List A) (r : R) (f : A → W) :
    (l.map (fun x => r • f x)).sum = r • (l.map f).sum := by
  induction l with
  | nil => exact (smul_zero r).symm
  | cons a l ih =>
    simp only [List.map_cons, List.sum_cons, ih, smul_add]

theorem symmetrize_add {n : ℕ} (a b : MultilinearMap R (fun _ : Fin n => V) W) :
    symmetrize (a + b) = symmetrize a + symmetrize b := by
  apply MultilinearMap.ext
  intro v
  simp only [symmetrize_apply, add_apply, list_sum_add, smul_add]

theorem symmetrize_smul {n : ℕ} (r : R) (a : MultilinearMap R (fun _ : Fin n => V) W) :
    symmetrize (r • a) = r • symmetrize a := by
  apply MultilinearMap.ext
  intro v
  simp only [symmetrize_apply, smul_apply, list_sum_smul]
  exact smul_comm _ _ _

/-- Symmetrization is a native linear endomorphism of the multilinear-map space. -/
def operator (n : ℕ) : (MultilinearMap R (fun _ : Fin n => V) W) →ₗ[R] (MultilinearMap R (fun _ : Fin n => V) W) where
  toFun := symmetrize
  map_add' := symmetrize_add
  map_smul' := symmetrize_smul

/-- The native submodule of symmetric multilinear maps. -/
def symmetricSubmodule (n : ℕ) : Submodule R (MultilinearMap R (fun _ : Fin n => V) W) where
  carrier := {a | IsSymmetric (R := R) (V := V) (W := W) (n := n) a}
  zero_mem' := by intro σ v; rfl
  add_mem' := by
    intro a b ha hb σ v
    change a (v ∘ σ) + b (v ∘ σ) = a v + b v
    rw [ha σ v, hb σ v]
  smul_mem' := by
    intro c a ha σ v
    change c • a (v ∘ σ) = c • a v
    rw [ha σ v]

@[simp] theorem mem_symmetricSubmodule {n : ℕ} (a : MultilinearMap R (fun _ : Fin n => V) W) :
    a ∈ symmetricSubmodule (R := R) (V := V) (W := W) n ↔ IsSymmetric a := Iff.rfl

/-- Symmetrization with its actual symmetric-submodule codomain. -/
def toSymmetric (n : ℕ) : (MultilinearMap R (fun _ : Fin n => V) W) →ₗ[R]
    symmetricSubmodule (R := R) (V := V) (W := W) n where
  toFun a := ⟨symmetrize a, symmetrize_isSymmetric a⟩
  map_add' a b := Subtype.ext (symmetrize_add a b)
  map_smul' c a := Subtype.ext (symmetrize_smul c a)

@[simp] theorem toSymmetric_coe {n : ℕ} (a : MultilinearMap R (fun _ : Fin n => V) W) :
    ((toSymmetric n a : symmetricSubmodule (R := R) (V := V) (W := W) n) :
      MultilinearMap R (fun _ : Fin n => V) W) = symmetrize a := rfl

/-- Proposition 12.14(a), explicitly in the two-argument-interchange formulation. -/
theorem symmetrize_isSwapSymmetric {n : ℕ} (a : MultilinearMap R (fun _ : Fin n => V) W) :
    IsSwapSymmetric (symmetrize a) :=
  (isSymmetric_iff_swaps _).mp (symmetrize_isSymmetric a)

variable [CharZero R]

theorem factorial_cancel (n : ℕ) (x : W) :
    (n.factorial : R)⁻¹ • (n.factorial • x) = x := by
  rw [← Nat.cast_smul_eq_nsmul R, ← mul_smul,
    inv_mul_cancel₀ (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)), one_smul]

theorem list_sum_const {A M : Type*} [AddCommMonoid M] (l : List A) (x : M) :
    (l.map fun _ => x).sum = l.length • x := by
  induction l with
  | nil => exact (zero_nsmul x).symm
  | cons a l ih =>
    simp only [List.map_cons, List.sum_cons, ih, List.length_cons, succ_nsmul]
    exact add_comm _ _

/-- A symmetric multilinear map is fixed by the actual factorial average. -/
theorem symmetrize_of_isSymmetric {n : ℕ} (a : MultilinearMap R (fun _ : Fin n => V) W)
    (ha : IsSymmetric a) : symmetrize a = a := by
  apply MultilinearMap.ext
  intro v
  rw [symmetrize_apply]
  have hm : (Permutations.finPermList n).map (fun (σ : Equiv.Perm (Fin n)) => a (v ∘ σ)) =
      (Permutations.finPermList n).map (fun _ => a v) := by
    apply List.map_congr_left
    intro σ _
    exact ha σ v
  rw [hm, list_sum_const, Permutations.length_finPermList, factorial_cancel]

/-- Lee, Proposition 12.14(b), in arbitrary degree. -/
theorem symmetrize_eq_self_iff {n : ℕ} (a : MultilinearMap R (fun _ : Fin n => V) W) :
    symmetrize a = a ↔ IsSymmetric a := by
  constructor
  · intro h
    exact h ▸ symmetrize_isSymmetric a
  · exact symmetrize_of_isSymmetric a

/-- Proposition 12.14(b), explicitly in the two-argument-interchange formulation. -/
theorem symmetrize_eq_self_iff_swaps {n : ℕ} (a : MultilinearMap R (fun _ : Fin n => V) W) :
    symmetrize a = a ↔ IsSwapSymmetric a :=
  (symmetrize_eq_self_iff a).trans (isSymmetric_iff_swaps a)

/-- The averaging map is a retraction onto the actual native symmetric submodule. -/
theorem toSymmetric_of_mem {n : ℕ}
    (a : symmetricSubmodule (R := R) (V := V) (W := W) n) :
    toSymmetric n (a : MultilinearMap R (fun _ : Fin n => V) W) = a :=
  Subtype.ext (symmetrize_of_isSymmetric (R := R) (V := V) (W := W) (n := n)
    (a : MultilinearMap R (fun _ : Fin n => V) W) a.property)

theorem symmetrize_idempotent {n : ℕ} (a : MultilinearMap R (fun _ : Fin n => V) W) :
    symmetrize (symmetrize a) = symmetrize a :=
  symmetrize_of_isSymmetric _ (symmetrize_isSymmetric a)

/-- Degree zero is included: the unique empty argument tuple is unchanged. -/
theorem symmetrize_degree_zero (a : MultilinearMap R (fun _ : Fin 0 => V) W) : symmetrize a = a := by
  apply symmetrize_of_isSymmetric
  intro σ v
  apply congrArg a
  funext i
  exact Fin.elim0 i

/-- Degree one is included: every permutation of the single argument is the identity. -/
theorem symmetrize_degree_one (a : MultilinearMap R (fun _ : Fin 1 => V) W) : symmetrize a = a := by
  apply symmetrize_of_isSymmetric
  intro σ v
  apply congrArg a
  funext i
  exact congrArg v ((Fin.eq_zero (σ i)).trans (Fin.eq_zero i).symm)

omit [CharZero R] in
/-- Pull back an actual native multilinear map by the given native linear map. -/
def pullback {n : ℕ} (a : MultilinearMap R (fun _ : Fin n => V) W) (F : U →ₗ[R] V) :
    MultilinearMap R (fun _ : Fin n => U) W where
  toFun v := a (fun i => F (v i))
  map_update_add' v i x y := by
    change a (fun j => F (Function.update v i (x + y) j)) =
      a (fun j => F (Function.update v i x j)) +
        a (fun j => F (Function.update v i y j))
    rw [map_update, map_update, map_update, F.map_add, a.map_update_add]
  map_update_smul' v i c x := by
    change a (fun j => F (Function.update v i (c • x) j)) =
      c • a (fun j => F (Function.update v i x j))
    rw [map_update, map_update, F.map_smul, a.map_update_smul]

omit [CharZero R] in
@[simp] theorem pullback_apply {n : ℕ} (a : MultilinearMap R (fun _ : Fin n => V) W) (F : U →ₗ[R] V)
    (v : Fin n → U) : pullback a F v = a (fun i => F (v i)) := rfl

omit [CharZero R] in
/-- Linear pullback commutes with symmetrization. -/
theorem pullback_symmetrize {n : ℕ} (a : MultilinearMap R (fun _ : Fin n => V) W) (F : U →ₗ[R] V) :
    pullback (symmetrize a) F = symmetrize (pullback a F) := by
  apply MultilinearMap.ext
  intro v
  simp only [pullback_apply, symmetrize_apply, Function.comp_def]

end Lee.ChoiceFree.Symmetrization
end -- Close the original anonymous public section.
end LeeChoiceFreePart17

/-! Part 18: Lee.LinearAlgebra.ChoiceFreeCommutingInvolutions
Source SHA256: 5c7bd46457c9b3699870c113ede7ad65c1deca485c8870f7cc437d07be177745
-/
section LeeChoiceFreePart18




/-!
# Explicit simultaneous decomposition for two commuting involutions

The four joint eigenspaces are genuine submodules.  Their product is linearly
equivalent to the original module by the four explicit half-projections.
No basis, eigenvector selection, dimension bound, or chosen complement is used.
-/

@[expose] public section

set_option autoImplicit false

namespace Lee.ChoiceFree.CommutingInvolutions

variable {R V W : Type*} [Field R]
  [AddCommGroup V] [Module R V] [AddCommGroup W] [Module R W]

/-- `false` denotes the positive sign, and `true` the negative sign. -/
def signed (b : Bool) (x : V) : V := if b then -x else x

theorem map_signed (A : V →ₗ[R] W) (b : Bool) (x : V) :
    A (signed b x) = signed b (A x) := by
  cases b
  · rfl
  · exact A.map_neg x

/-- The native plus or minus eigenspace selected by a Boolean sign. -/
def eigenspace (s : V →ₗ[R] V) (b : Bool) : Submodule R V :=
  match b with
  | false => Involution.fixed s
  | true => Involution.antiFixed s

theorem mem_eigenspace_iff (s : V →ₗ[R] V) (b : Bool) (x : V) :
    x ∈ eigenspace s b ↔ s x = signed b x := by
  cases b <;> rfl

/-- The actual half-projection selected by the sign. -/
def projection (s : V →ₗ[R] V) (b : Bool) : V →ₗ[R] V :=
  match b with
  | false => Involution.plus s
  | true => Involution.minus s

theorem projection_mem (s : V →ₗ[R] V) (hs : Function.Involutive s)
    (b : Bool) (x : V) : projection s b x ∈ eigenspace s b := by
  cases b
  · exact Involution.plus_mem s hs x
  · exact Involution.minus_mem s hs x

theorem map_projection (s : V →ₗ[R] V) (t : W →ₗ[R] W)
    (A : V →ₗ[R] W) (hA : ∀ x, A (s x) = t (A x)) (b : Bool) (x : V) :
    A (projection s b x) = projection t b (A x) := by
  cases b
  · exact Involution.map_plus s t A hA x
  · exact Involution.map_minus s t A hA x

/-- The intersection is constructed directly, avoiding an unrelated lattice bundle. -/
def joint (s t : V →ₗ[R] V) (a b : Bool) : Submodule R V where
  carrier := {x | x ∈ eigenspace s a ∧ x ∈ eigenspace t b}
  zero_mem' := ⟨(eigenspace s a).zero_mem, (eigenspace t b).zero_mem⟩
  add_mem' hx hy := ⟨(eigenspace s a).add_mem hx.1 hy.1,
    (eigenspace t b).add_mem hx.2 hy.2⟩
  smul_mem' c _x hx := ⟨(eigenspace s a).smul_mem c hx.1,
    (eigenspace t b).smul_mem c hx.2⟩

theorem mem_joint_iff (s t : V →ₗ[R] V) (a b : Bool) (x : V) :
    x ∈ joint s t a b ↔ x ∈ eigenspace s a ∧ x ∈ eigenspace t b := Iff.rfl

/-- The joint projection, evaluated first in the first involution. -/
def jointProjection (s t : V →ₗ[R] V) (a b : Bool) : V →ₗ[R] V :=
  (projection t b).comp (projection s a)

theorem jointProjection_apply (s t : V →ₗ[R] V) (a b : Bool) (x : V) :
    jointProjection s t a b x = projection t b (projection s a x) := rfl

theorem jointProjection_mem (s t : V →ₗ[R] V)
    (hs : Function.Involutive s) (ht : Function.Involutive t)
    (hc : ∀ x, s (t x) = t (s x)) (a b : Bool) (x : V) :
    jointProjection s t a b x ∈ joint s t a b := by
  constructor
  · apply (mem_eigenspace_iff s a _).mpr
    change s (projection t b (projection s a x)) =
      signed a (projection t b (projection s a x))
    rw [map_projection t t s hc,
      (mem_eigenspace_iff s a _).mp (projection_mem s hs a x), map_signed]
  · exact projection_mem t ht b (projection s a x)

theorem projections_commute (s t : V →ₗ[R] V)
    (hc : ∀ x, s (t x) = t (s x)) (a b : Bool) (x : V) :
    projection s a (projection t b x) = projection t b (projection s a x) := by
  apply map_projection t t (projection s a)
  intro y
  exact (map_projection s s t (fun z => (hc z).symm) a y).symm

theorem jointProjection_swap (s t : V →ₗ[R] V)
    (hc : ∀ x, s (t x) = t (s x)) (a b : Bool) (x : V) :
    jointProjection s t a b x = jointProjection t s b a x :=
  (projections_commute s t hc a b x).symm

theorem mapsTo_joint (s t : V →ₗ[R] V) (s' t' : W →ₗ[R] W)
    (A : V →ₗ[R] W) (hAs : ∀ x, A (s x) = s' (A x))
    (hAt : ∀ x, A (t x) = t' (A x)) (a b : Bool) {x : V}
    (hx : x ∈ joint s t a b) : A x ∈ joint s' t' a b := by
  constructor
  · apply (mem_eigenspace_iff s' a _).mpr
    rw [← hAs, (mem_eigenspace_iff s a _).mp hx.1, map_signed]
  · apply (mem_eigenspace_iff t' b _).mpr
    rw [← hAt, (mem_eigenspace_iff t b _).mp hx.2, map_signed]

/-- Intertwiners restrict to actual joint eigenspaces. -/
def jointMap (s t : V →ₗ[R] V) (s' t' : W →ₗ[R] W)
    (A : V →ₗ[R] W) (hAs : ∀ x, A (s x) = s' (A x))
    (hAt : ∀ x, A (t x) = t' (A x)) (a b : Bool) :
    joint s t a b →ₗ[R] joint s' t' a b where
  toFun x := ⟨A x, mapsTo_joint s t s' t' A hAs hAt a b x.property⟩
  map_add' x y := Subtype.ext (A.map_add x y)
  map_smul' c x := Subtype.ext (A.map_smul c x)

theorem map_jointProjection (s t : V →ₗ[R] V) (s' t' : W →ₗ[R] W)
    (A : V →ₗ[R] W) (hAs : ∀ x, A (s x) = s' (A x))
    (hAt : ∀ x, A (t x) = t' (A x)) (a b : Bool) (x : V) :
    A (jointProjection s t a b x) = jointProjection s' t' a b (A x) := by
  rw [jointProjection_apply, map_projection t t' A hAt,
    map_projection s s' A hAs, jointProjection_apply]

variable [CharZero R]

theorem projection_on_eigenspace (s : V →ₗ[R] V) (a b : Bool)
    {x : V} (hx : x ∈ eigenspace s b) :
    projection s a x = if a == b then x else 0 := by
  cases a <;> cases b
  · exact Involution.plus_fixed s hx
  · exact Involution.plus_antiFixed s hx
  · exact Involution.minus_fixed s hx
  · exact Involution.minus_antiFixed s hx

theorem jointProjection_on_joint (s t : V →ₗ[R] V) (a b c d : Bool)
    {x : V} (hx : x ∈ joint s t c d) :
    jointProjection s t a b x = if (a == c) && (b == d) then x else 0 := by
  rw [jointProjection_apply, projection_on_eigenspace s a c hx.1]
  cases a <;> cases c
  · exact projection_on_eigenspace t b d hx.2
  · exact (projection t b).map_zero
  · exact (projection t b).map_zero
  · exact projection_on_eigenspace t b d hx.2

theorem jointProjection_idempotent (s t : V →ₗ[R] V)
    (hs : Function.Involutive s) (ht : Function.Involutive t)
    (hc : ∀ x, s (t x) = t (s x)) (a b : Bool) (x : V) :
    jointProjection s t a b (jointProjection s t a b x) = jointProjection s t a b x := by
  have h := jointProjection_on_joint s t a b a b (jointProjection_mem s t hs ht hc a b x)
  cases a <;> cases b <;> exact h

theorem jointProjection_product (s t : V →ₗ[R] V)
    (hs : Function.Involutive s) (ht : Function.Involutive t)
    (hc : ∀ x, s (t x) = t (s x)) (a b c d : Bool) (x : V) :
    jointProjection s t a b (jointProjection s t c d x) =
      if (a == c) && (b == d) then jointProjection s t c d x else 0 :=
  jointProjection_on_joint s t a b c d (jointProjection_mem s t hs ht hc c d x)

theorem jointProjection_image_iff (s t : V →ₗ[R] V)
    (hs : Function.Involutive s) (ht : Function.Involutive t)
    (hc : ∀ x, s (t x) = t (s x)) (a b : Bool) (x : V) :
    x ∈ Projection.image (jointProjection s t a b) ↔ x ∈ joint s t a b := by
  constructor
  · rintro ⟨y, rfl⟩
    exact jointProjection_mem s t hs ht hc a b y
  · intro hx
    refine ⟨x, ?_⟩
    have h := jointProjection_on_joint s t a b a b hx
    cases a <;> cases b <;> exact h

/-- The four genuine joint eigenspaces, in the order ++,+-,-+,--. -/
abbrev Coordinates (s t : V →ₗ[R] V) :=
  (joint s t false false × joint s t false true) ×
    (joint s t true false × joint s t true true)

/-- The four projectors, with their actual submodule membership proofs. -/
def coordinates (s t : V →ₗ[R] V)
    (hs : Function.Involutive s) (ht : Function.Involutive t)
    (hc : ∀ x, s (t x) = t (s x)) : V →ₗ[R] Coordinates s t where
  toFun x :=
    ((⟨jointProjection s t false false x, jointProjection_mem s t hs ht hc false false x⟩,
      ⟨jointProjection s t false true x, jointProjection_mem s t hs ht hc false true x⟩),
     (⟨jointProjection s t true false x, jointProjection_mem s t hs ht hc true false x⟩,
      ⟨jointProjection s t true true x, jointProjection_mem s t hs ht hc true true x⟩))
  map_add' x y := by
    apply Prod.ext <;> apply Prod.ext <;> apply Subtype.ext
    all_goals exact (jointProjection s t _ _).map_add x y
  map_smul' c x := by
    apply Prod.ext <;> apply Prod.ext <;> apply Subtype.ext
    all_goals exact (jointProjection s t _ _).map_smul c x

/-- The inverse formula adds the four vectors. -/
def sumCoordinates (s t : V →ₗ[R] V) (u : Coordinates s t) : V :=
  ((u.1.1 : V) + (u.1.2 : V)) + ((u.2.1 : V) + (u.2.2 : V))

theorem sum_coordinates (s t : V →ₗ[R] V)
    (hs : Function.Involutive s) (ht : Function.Involutive t)
    (hc : ∀ x, s (t x) = t (s x)) (x : V) :
    sumCoordinates s t (coordinates s t hs ht hc x) = x := by
  change (Involution.plus t (Involution.plus s x) + Involution.minus t (Involution.plus s x)) +
    (Involution.plus t (Involution.minus s x) + Involution.minus t (Involution.minus s x)) = x
  rw [Involution.plus_add_minus, Involution.plus_add_minus, Involution.plus_add_minus]

theorem coordinates_sum (s t : V →ₗ[R] V)
    (hs : Function.Involutive s) (ht : Function.Involutive t)
    (hc : ∀ x, s (t x) = t (s x)) (u : Coordinates s t) :
    coordinates s t hs ht hc (sumCoordinates s t u) = u := by
  apply Prod.ext <;> apply Prod.ext <;> apply Subtype.ext
  all_goals
    change jointProjection s t _ _
      (((u.1.1 : V) + (u.1.2 : V)) + ((u.2.1 : V) + (u.2.2 : V))) = _
    rw [(jointProjection s t _ _).map_add,
      (jointProjection s t _ _).map_add, (jointProjection s t _ _).map_add,
      jointProjection_on_joint s t _ _ false false u.1.1.property,
      jointProjection_on_joint s t _ _ false true u.1.2.property,
      jointProjection_on_joint s t _ _ true false u.2.1.property,
      jointProjection_on_joint s t _ _ true true u.2.2.property]
    simp only [show (false == false) = true from rfl,
      show (false == true) = false from rfl,
      show (true == false) = false from rfl,
      show (true == true) = true from rfl,
      Bool.true_and, Bool.false_and, Bool.false_eq_true, ↓reduceIte, add_zero, zero_add]

/-- Simultaneous diagonalization of two commuting involutions without a basis. -/
def decomposition (s t : V →ₗ[R] V)
    (hs : Function.Involutive s) (ht : Function.Involutive t)
    (hc : ∀ x, s (t x) = t (s x)) : V ≃ₗ[R] Coordinates s t where
  toFun := coordinates s t hs ht hc
  invFun := sumCoordinates s t
  left_inv := sum_coordinates s t hs ht hc
  right_inv := coordinates_sum s t hs ht hc
  map_add' := (coordinates s t hs ht hc).map_add
  map_smul' := (coordinates s t hs ht hc).map_smul

theorem decomposition_symm (s t : V →ₗ[R] V)
    (hs : Function.Involutive s) (ht : Function.Involutive t)
    (hc : ∀ x, s (t x) = t (s x)) (u : Coordinates s t) :
    (decomposition s t hs ht hc).symm u = sumCoordinates s t u := rfl

theorem existsUnique_decomposition (s t : V →ₗ[R] V)
    (hs : Function.Involutive s) (ht : Function.Involutive t)
    (hc : ∀ x, s (t x) = t (s x)) (x : V) :
    ∃! u : Coordinates s t, sumCoordinates s t u = x := by
  refine ⟨coordinates s t hs ht hc x, sum_coordinates s t hs ht hc x, ?_⟩
  intro u hu
  apply (decomposition s t hs ht hc).symm.injective
  exact hu.trans (sum_coordinates s t hs ht hc x).symm

/-- Invariance makes opposite eigenspaces orthogonal; symmetry of the form is not needed. -/
theorem invariant_bilinear_opposite (s : V →ₗ[R] V)
    (B : V →ₗ[R] V →ₗ[R] R) (hB : ∀ x y, B (s x) (s y) = B x y)
    (a b : Bool) (hab : a ≠ b) {x y : V}
    (hx : x ∈ eigenspace s a) (hy : y ∈ eigenspace s b) : B x y = 0 := by
  have h := hB x y
  rw [(mem_eigenspace_iff s a x).mp hx, (mem_eigenspace_iff s b y).mp hy] at h
  have hneg : -B x y = B x y := by
    cases a <;> cases b
    · exact (hab rfl).elim
    · change B x (-y) = B x y at h
      rw [(B x).map_neg] at h
      exact h
    · change B (-x) y = B x y at h
      rw [B.map_neg] at h
      exact h
    · exact (hab rfl).elim
  have hadd : B x y + B x y = 0 := by
    calc
      B x y + B x y = -B x y + B x y := congrArg (fun z => z + B x y) hneg.symm
      _ = 0 := neg_add_cancel _
  have hh := Involution.half_double (R := R) (B x y)
  rw [hadd, smul_zero] at hh
  exact hh.symm

/-- Distinct joint signs are orthogonal for any form invariant under both maps. -/
theorem invariant_bilinear_joint (s t : V →ₗ[R] V)
    (B : V →ₗ[R] V →ₗ[R] R)
    (hBs : ∀ x y, B (s x) (s y) = B x y)
    (hBt : ∀ x y, B (t x) (t y) = B x y)
    (a b c d : Bool) (hne : (a, b) ≠ (c, d))
    {x y : V} (hx : x ∈ joint s t a b) (hy : y ∈ joint s t c d) : B x y = 0 := by
  by_cases hac : a = c
  · have hbd : b ≠ d := fun hbd => hne (Prod.ext hac hbd)
    exact invariant_bilinear_opposite t B hBt b d hbd hx.2 hy.2
  · exact invariant_bilinear_opposite s B hBs a c hac hx.1 hy.1

theorem eq_zero_of_eigenspaces (s : V →ₗ[R] V) (a b : Bool) (hab : a ≠ b)
    {x : V} (hx : x ∈ eigenspace s a) (hy : x ∈ eigenspace s b) : x = 0 := by
  cases a <;> cases b
  · exact (hab rfl).elim
  · exact Involution.fixed_inter_antiFixed hx hy
  · exact Involution.fixed_inter_antiFixed hy hx
  · exact (hab rfl).elim

theorem eq_zero_of_distinct_joints (s t : V →ₗ[R] V)
    (a b c d : Bool) (hne : (a, b) ≠ (c, d))
    {x : V} (hx : x ∈ joint s t a b) (hy : x ∈ joint s t c d) : x = 0 := by
  by_cases hac : a = c
  · exact eq_zero_of_eigenspaces t b d (fun hbd => hne (Prod.ext hac hbd)) hx.2 hy.2
  · exact eq_zero_of_eigenspaces s a c hac hx.1 hy.1

end Lee.ChoiceFree.CommutingInvolutions
end -- Close the original anonymous public section.
end LeeChoiceFreePart18

/-! Part 19: Lee.Lie.ChoiceFreeJointEigenspaces
Source SHA256: 49bcc3a86f2f4b063bf923983cc64e0d75e79e2115e20fffea3a620e51da2271
-/
section LeeChoiceFreePart19





/-!
# Joint signs of Lie algebra automorphisms

Joint eigenspaces for an arbitrary indexed family satisfy the sign-multiplication
bracket rule and are Lie triple systems.  For two commuting involutions the
explicit four-factor decomposition gives a full Klein-four grading.  No
decomposition or spanning claim is made for an arbitrary infinite family.
-/

@[expose] public section

set_option autoImplicit false

namespace Lee.Lie.JointEigenspaces

open Lee.ChoiceFree.CommutingInvolutions

variable {R L I : Type*} [Field R] [LieRing L] [LieAlgebra R L]

theorem lie_signed (a b : Bool) (x y : L) :
    ⁅signed a x, signed b y⁆ = signed (Bool.xor a b) ⁅x, y⁆ := by
  cases a <;> cases b
  · rfl
  · exact lie_neg x y
  · exact neg_lie x y
  · change ⁅-x, -y⁆ = ⁅x, y⁆
    rw [neg_lie, lie_neg, neg_neg]

theorem lie_eigenspace (σ : L ≃ₗ⁅R⁆ L) (a b : Bool)
    {x y : L} (hx : x ∈ eigenspace σ.toLinearMap a)
    (hy : y ∈ eigenspace σ.toLinearMap b) :
    ⁅x, y⁆ ∈ eigenspace σ.toLinearMap (Bool.xor a b) := by
  apply (mem_eigenspace_iff σ.toLinearMap _ _).mpr
  change σ ⁅x, y⁆ = signed (Bool.xor a b) ⁅x, y⁆
  have hx' : σ x = signed a x := (mem_eigenspace_iff σ.toLinearMap a x).mp hx
  have hy' : σ y = signed b y := (mem_eigenspace_iff σ.toLinearMap b y).mp hy
  rw [σ.map_lie, hx', hy', lie_signed]

/-- Joint eigenspaces indexed by actual sign functions. -/
def family (σ : I → L ≃ₗ⁅R⁆ L) (ε : I → Bool) : Submodule R L where
  carrier := {x | ∀ i, x ∈ eigenspace (σ i).toLinearMap (ε i)}
  zero_mem' i := (eigenspace (σ i).toLinearMap (ε i)).zero_mem
  add_mem' hx hy i := (eigenspace (σ i).toLinearMap (ε i)).add_mem (hx i) (hy i)
  smul_mem' c _x hx i := (eigenspace (σ i).toLinearMap (ε i)).smul_mem c (hx i)

theorem mem_family_iff (σ : I → L ≃ₗ⁅R⁆ L) (ε : I → Bool) (x : L) :
    x ∈ family σ ε ↔ ∀ i, σ i x = signed (ε i) x := by
  constructor
  · intro hx i
    exact (mem_eigenspace_iff (σ i).toLinearMap (ε i) x).mp (hx i)
  · intro hx i
    exact (mem_eigenspace_iff (σ i).toLinearMap (ε i) x).mpr (hx i)

theorem lie_family (σ : I → L ≃ₗ⁅R⁆ L) (ε δ : I → Bool)
    {x y : L} (hx : x ∈ family σ ε) (hy : y ∈ family σ δ) :
    ⁅x, y⁆ ∈ family σ (fun i => Bool.xor (ε i) (δ i)) :=
  fun i => lie_eigenspace (σ i) (ε i) (δ i) (hx i) (hy i)

/-- The common fixed vectors form an actual Lie subalgebra, for any family. -/
def fixedFamily (σ : I → L ≃ₗ⁅R⁆ L) : LieSubalgebra R L where
  toSubmodule := family σ (fun _ => false)
  lie_mem' hx hy := lie_family σ (fun _ => false) (fun _ => false) hx hy

theorem mem_fixedFamily_iff (σ : I → L ≃ₗ⁅R⁆ L) (x : L) :
    x ∈ fixedFamily σ ↔ ∀ i, σ i x = x := Iff.rfl

theorem lie_same_family (σ : I → L ≃ₗ⁅R⁆ L) (ε : I → Bool)
    {x y : L} (hx : x ∈ family σ ε) (hy : y ∈ family σ ε) :
    ⁅x, y⁆ ∈ fixedFamily σ := by
  intro i
  have h := lie_eigenspace (σ i) (ε i) (ε i) (hx i) (hy i)
  simpa only [Bool.xor_self] using h

theorem lie_fixed_family (σ : I → L ≃ₗ⁅R⁆ L) (ε : I → Bool)
    {x y : L} (hx : x ∈ fixedFamily σ) (hy : y ∈ family σ ε) :
    ⁅x, y⁆ ∈ family σ ε := by
  intro i
  have h := lie_eigenspace (σ i) false (ε i) (hx i) (hy i)
  simpa only [Bool.false_xor] using h

/-- Every fixed sign sector is closed under the Lie triple product. -/
theorem lie_triple_family (σ : I → L ≃ₗ⁅R⁆ L) (ε : I → Bool)
    {x y z : L} (hx : x ∈ family σ ε) (hy : y ∈ family σ ε)
    (hz : z ∈ family σ ε) : ⁅⁅x, y⁆, z⁆ ∈ family σ ε :=
  lie_fixed_family σ ε (lie_same_family σ ε hx hy) hz

/-- All sixteen bracket inclusions for the four joint sign sectors. -/
theorem lie_joint (σ τ : L ≃ₗ⁅R⁆ L) (a b c d : Bool)
    {x y : L} (hx : x ∈ joint σ.toLinearMap τ.toLinearMap a b)
    (hy : y ∈ joint σ.toLinearMap τ.toLinearMap c d) :
    ⁅x, y⁆ ∈ joint σ.toLinearMap τ.toLinearMap (Bool.xor a c) (Bool.xor b d) :=
  ⟨lie_eigenspace σ a c hx.1 hy.1, lie_eigenspace τ b d hx.2 hy.2⟩

/-- The degree-zero component of the two-symmetry grading. -/
def jointFixedSubalgebra (σ τ : L ≃ₗ⁅R⁆ L) : LieSubalgebra R L where
  toSubmodule := joint σ.toLinearMap τ.toLinearMap false false
  lie_mem' hx hy := lie_joint σ τ false false false false hx hy

variable [CharZero R]

/-- The actual four-component decomposition for two commuting involutive automorphisms. -/
def decomposition (σ τ : L ≃ₗ⁅R⁆ L)
    (hσ : Function.Involutive σ) (hτ : Function.Involutive τ)
    (hc : ∀ x, σ (τ x) = τ (σ x)) :
    L ≃ₗ[R] Coordinates σ.toLinearMap τ.toLinearMap :=
  Lee.ChoiceFree.CommutingInvolutions.decomposition σ.toLinearMap τ.toLinearMap hσ hτ hc

theorem existsUnique_decomposition (σ τ : L ≃ₗ⁅R⁆ L)
    (hσ : Function.Involutive σ) (hτ : Function.Involutive τ)
    (hc : ∀ x, σ (τ x) = τ (σ x)) (x : L) :
    ∃! u : Coordinates σ.toLinearMap τ.toLinearMap,
      sumCoordinates σ.toLinearMap τ.toLinearMap u = x :=
  Lee.ChoiceFree.CommutingInvolutions.existsUnique_decomposition
    σ.toLinearMap τ.toLinearMap hσ hτ hc x

/-- Signs differing at an actual symmetry have trivial intersection. -/
theorem family_intersection_zero (σ : I → L ≃ₗ⁅R⁆ L) (ε δ : I → Bool)
    (i : I) (hi : ε i ≠ δ i) {x : L}
    (hx : x ∈ family σ ε) (hy : x ∈ family σ δ) : x = 0 :=
  eq_zero_of_eigenspaces (σ i).toLinearMap (ε i) (δ i) hi (hx i) (hy i)

/-- Invariant forms annihilate sectors whose signs differ at a specified symmetry. -/
theorem invariant_bilinear_family (σ : I → L ≃ₗ⁅R⁆ L)
    (B : L →ₗ[R] L →ₗ[R] R) (hB : ∀ i x y, B (σ i x) (σ i y) = B x y)
    (ε δ : I → Bool) (i : I) (hi : ε i ≠ δ i)
    {x y : L} (hx : x ∈ family σ ε) (hy : y ∈ family σ δ) : B x y = 0 :=
  invariant_bilinear_opposite (σ i).toLinearMap B (hB i) (ε i) (δ i) hi (hx i) (hy i)

theorem invariant_bilinear_joint (σ τ : L ≃ₗ⁅R⁆ L)
    (B : L →ₗ[R] L →ₗ[R] R)
    (hBσ : ∀ x y, B (σ x) (σ y) = B x y)
    (hBτ : ∀ x y, B (τ x) (τ y) = B x y)
    (a b c d : Bool) (hne : (a, b) ≠ (c, d))
    {x y : L} (hx : x ∈ joint σ.toLinearMap τ.toLinearMap a b)
    (hy : y ∈ joint σ.toLinearMap τ.toLinearMap c d) : B x y = 0 :=
  Lee.ChoiceFree.CommutingInvolutions.invariant_bilinear_joint
    σ.toLinearMap τ.toLinearMap B hBσ hBτ a b c d hne hx hy

end Lee.Lie.JointEigenspaces
end -- Close the original anonymous public section.
end LeeChoiceFreePart19

