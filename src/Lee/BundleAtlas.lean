module
public import Lee.ExteriorTopology
public import Mathlib.Algebra.BigOperators.Group.List.Basic
public import Mathlib.Algebra.Field.Defs
public import Mathlib.Algebra.Lie.Subalgebra
public import Mathlib.Algebra.Ring.Parity
public import Mathlib.Data.Finite.Defs
public import Mathlib.Data.List.FinRange
public import Mathlib.Data.List.Nodup
public import Mathlib.Data.Nat.Cast.Field
public import Mathlib.Data.Nat.Choose.Basic
public import Mathlib.Data.Nat.Factorial.Basic
public import Mathlib.Data.Nat.Find
public import Mathlib.Data.Nat.Pairing
public import Mathlib.Data.Set.Countable
public import Mathlib.Data.Sigma.Basic
public import Mathlib.GroupTheory.Perm.Basic
public import Mathlib.LinearAlgebra.Alternating.Basic
public import Mathlib.LinearAlgebra.BilinearForm.Properties
public import Mathlib.LinearAlgebra.Multilinear.Basic
public import Mathlib.LinearAlgebra.Prod
public import Mathlib.Logic.Encodable.Basic
public import Mathlib.Logic.Function.Defs
public import Mathlib.Order.Filter.AtTopBot.Basic
public import Mathlib.Tactic.Abel
public import Mathlib.Topology.Algebra.Module.Equiv
public import Mathlib.Topology.Bases
public import Mathlib.Topology.ContinuousMap.Basic
public import Mathlib.Topology.Defs.Induced
public import Mathlib.Topology.Defs.Sequences
public import Mathlib.Topology.Homeomorph.Defs
public import Mathlib.Topology.Neighborhoods
public meta import Lean.Elab.Tactic.Omega
set_option autoImplicit false
set_option Elab.async false

/-! Part 101: Lee.Topology.ChoiceFreeOpenAtlas
Source SHA256: 41b75dd2bef2de671fc5cca2b0e787347d6442e74929894f29c104022a6e2735
-/
section LeeChoiceFreePart101




/-!
# A topology from compatible supplied charts, without chart selection

The carrier and the actual coordinate equivalences are supplied data. A set in
the carrier is open exactly when every chart parameterization pulls it back to
an open set. Open overlap domains and continuous transition maps imply that
each parameterization is open and each coordinate equivalence is an actual
native homeomorphism for the constructed subspace topology.

An existential cover is used only inside proposition-valued proofs. No chart
is selected as data at any point, and no global function is manufactured from
merely existential compatible local values.
-/

@[expose] public section
set_option autoImplicit false

namespace Lee.Topology.ChoiceFree.OpenAtlas

open Set

universe u v w z

/-- An indexed family of actual coordinate equivalences on a supplied carrier.
Coverage and topological compatibility are separate propositions. -/
structure ChartData (ι : Type u) (T : Type v) (Y : ι → Type w) where
  source : ι → Set T
  coordinate : ∀ i, source i ≃ Y i

variable {ι : Type u} {T : Type v} {Y : ι → Type w}

namespace ChartData

/-- The actual parameterization obtained from the supplied inverse coordinate map. -/
def param (A : ChartData ι T Y) (i : ι) : Y i → T :=
  fun y => ((A.coordinate i).symm y).val

theorem param_mem_source (A : ChartData ι T Y) (i : ι) (y : Y i) :
    A.param i y ∈ A.source i := ((A.coordinate i).symm y).property

@[simp] theorem param_coordinate (A : ChartData ι T Y) (i : ι) (x : A.source i) :
    A.param i (A.coordinate i x) = x.val :=
  congrArg Subtype.val ((A.coordinate i).symm_apply_apply x)

@[simp] theorem coordinate_param (A : ChartData ι T Y) (i : ι) (y : Y i) :
    A.coordinate i ⟨A.param i y, A.param_mem_source i y⟩ = y :=
  (A.coordinate i).apply_symm_apply y

theorem param_injective (A : ChartData ι T Y) (i : ι) :
    Function.Injective (A.param i) := by
  intro x y h
  exact (A.coordinate i).symm.injective (Subtype.ext h)

theorem source_eq_range_param (A : ChartData ι T Y) (i : ι) :
    A.source i = Set.range (A.param i) := by
  apply Set.ext
  intro x
  constructor
  · intro hx
    exact ⟨A.coordinate i ⟨x, hx⟩, A.param_coordinate i ⟨x, hx⟩⟩
  · rintro ⟨y, rfl⟩
    exact A.param_mem_source i y

/-- The overlap, expressed as a subset of the first coordinate model. -/
def overlap (A : ChartData ι T Y) (i j : ι) : Set (Y i) :=
  {y | A.param i y ∈ A.source j}

/-- The actual transition map on its exact overlap domain. -/
def transition (A : ChartData ι T Y) (i j : ι) : A.overlap i j → Y j :=
  fun y => A.coordinate j ⟨A.param i y.val, y.property⟩

theorem param_transition (A : ChartData ι T Y) (i j : ι)
    (y : A.overlap i j) :
    A.param j (A.transition i j y) = A.param i y.val :=
  A.param_coordinate j ⟨A.param i y.val, y.property⟩

@[simp] theorem transition_self (A : ChartData ι T Y) (i : ι)
    (y : A.overlap i i) : A.transition i i y = y.val :=
  A.coordinate_param i y.val

/-- The map from the disjoint union of all chart models to the supplied carrier. -/
def sumParam (A : ChartData ι T Y) : Sigma Y → T :=
  fun p => A.param p.1 p.2

@[simp] theorem sumParam_mk (A : ChartData ι T Y) (i : ι) (y : Y i) :
    A.sumParam ⟨i, y⟩ = A.param i y := rfl

theorem sumParam_surjective (A : ChartData ι T Y)
    (hcover : ∀ x : T, ∃ i, x ∈ A.source i) :
    Function.Surjective A.sumParam := by
  intro x
  obtain ⟨i, hi⟩ := hcover x
  exact ⟨⟨i, A.coordinate i ⟨x, hi⟩⟩, A.param_coordinate i ⟨x, hi⟩⟩

end ChartData

variable (A : ChartData ι T Y) (tY : ∀ i, TopologicalSpace (Y i))

/-- The actual final topology of all supplied chart parameterizations. -/
@[instance_reducible]
def atlasTopology : TopologicalSpace T where
  IsOpen U := ∀ i, (tY i).IsOpen (A.param i ⁻¹' U)
  isOpen_univ := fun i => (tY i).isOpen_univ
  isOpen_inter _ _ hU hV := fun i => (tY i).isOpen_inter _ _ (hU i) (hV i)
  isOpen_sUnion S hS := fun i =>
    (coinducedTopology (A.param i) (tY i)).isOpen_sUnion S
      (fun U hU => hS U hU i)

theorem isOpen_atlas_iff (U : Set T) :
    @IsOpen T (atlasTopology A tY) U ↔
      ∀ i, @IsOpen (Y i) (tY i) (A.param i ⁻¹' U) := Iff.rfl

/-- The coordinate overlap hypotheses, stated before a total topology is chosen. -/
structure Compatible : Prop where
  overlap_open : ∀ i j, @IsOpen (Y i) (tY i) (A.overlap i j)
  transition_continuous : ∀ i j,
    @Continuous (A.overlap i j) (Y j)
      (@subspaceTopology (Y i) (tY i) (A.overlap i j)) (tY j)
      (A.transition i j)

/-- Every parameterization is continuous for the constructed topology. -/
theorem continuous_param (i : ι) :
    @Continuous (Y i) T (tY i) (atlasTopology A tY) (A.param i) :=
  @Continuous.mk (Y i) T (tY i) (atlasTopology A tY) (A.param i)
    (fun _ hU => hU i)

/-- Maps out of the total carrier are continuous exactly when all their chart
parameterizations are continuous. Coverage is not needed for this final property. -/
theorem continuous_from_atlas_iff {Z : Type z} (tZ : TopologicalSpace Z) (f : T → Z) :
    @Continuous T Z (atlasTopology A tY) tZ f ↔
      ∀ i, @Continuous (Y i) Z (tY i) tZ (f ∘ A.param i) := by
  constructor
  · intro hf i
    exact @Continuous.mk (Y i) Z (tY i) tZ (f ∘ A.param i)
      (fun U hU => (@Continuous.isOpen_preimage T Z (atlasTopology A tY) tZ f hf U hU) i)
  · intro hf
    exact @Continuous.mk T Z (atlasTopology A tY) tZ f
      (fun U hU i => @Continuous.isOpen_preimage (Y i) Z (tY i) tZ
        (f ∘ A.param i) (hf i) U hU)

/-- Each source is open because every overlap domain is open. -/
theorem isOpen_source (h : Compatible A tY) (i : ι) :
    @IsOpen T (atlasTopology A tY) (A.source i) :=
  fun j => h.overlap_open j i

/-- Compatibility makes every actual parameterization an open map. -/
theorem isOpenMap_param (h : Compatible A tY) (i : ι) :
    @IsOpenMap (Y i) T (tY i) (atlasTopology A tY) (A.param i) := by
  intro U hU j
  let : TopologicalSpace (Y j) := tY j
  let : TopologicalSpace (A.overlap j i) := subspaceTopology (A.overlap j i)
  have hpre : IsOpen (A.transition j i ⁻¹' U) :=
    @Continuous.isOpen_preimage (A.overlap j i) (Y i)
      (@subspaceTopology (Y j) (tY j) (A.overlap j i)) (tY i)
      (A.transition j i) (h.transition_continuous j i) U hU
  have himg : IsOpen (Subtype.val '' (A.transition j i ⁻¹' U)) :=
    isOpenMap_subspaceInclusion (A.overlap j i) (h.overlap_open j i) _ hpre
  have heq : Subtype.val '' (A.transition j i ⁻¹' U) =
      A.param j ⁻¹' (A.param i '' U) := by
    apply Set.ext
    intro y
    constructor
    · rintro ⟨z, hz, rfl⟩
      exact ⟨A.transition j i z, hz, A.param_transition j i z⟩
    · rintro ⟨x, hx, heq⟩
      have hy : A.param j y ∈ A.source i := heq ▸ A.param_mem_source i x
      refine ⟨⟨y, hy⟩, ?_, rfl⟩
      have htrans : A.transition j i ⟨y, hy⟩ = x := by
        apply A.param_injective i
        exact (A.param_transition j i ⟨y, hy⟩).trans heq.symm
      change A.transition j i ⟨y, hy⟩ ∈ U
      rw [htrans]
      exact hx
  exact heq ▸ himg

/-- Every supplied coordinate equivalence is an actual native homeomorphism
from the corresponding open subspace of the constructed total space. -/
def chartHomeomorph (h : Compatible A tY) (i : ι) :
    @Homeomorph (A.source i) (Y i)
      (@subspaceTopology T (atlasTopology A tY) (A.source i)) (tY i) := by
  letI : TopologicalSpace (A.source i) :=
    @subspaceTopology T (atlasTopology A tY) (A.source i)
  letI : TopologicalSpace (Y i) := tY i
  refine { toEquiv := A.coordinate i, continuous_toFun := ?_, continuous_invFun := ?_ }
  · refine @Continuous.mk (A.source i) (Y i)
      (@subspaceTopology T (atlasTopology A tY) (A.source i)) (tY i)
      (A.coordinate i) ?_
    intro U hU
    refine ⟨A.param i '' U, isOpenMap_param A tY h i U hU, ?_⟩
    apply Set.ext
    intro x
    constructor
    · rintro ⟨y, hy, heq⟩
      have hxy : A.coordinate i x = y := by
        apply A.param_injective i
        exact (A.param_coordinate i x).trans heq.symm
      change A.coordinate i x ∈ U
      rw [hxy]
      exact hy
    · intro hx
      exact ⟨A.coordinate i x, hx, A.param_coordinate i x⟩
  · exact (continuous_to_induced_iff Subtype.val (A.coordinate i).symm
      (atlasTopology A tY) (tY i)).2 (continuous_param A tY i)

@[simp] theorem chartHomeomorph_apply (h : Compatible A tY) (i : ι) (x : A.source i) :
    (@Homeomorph.toEquiv (A.source i) (Y i)
      (@subspaceTopology T (atlasTopology A tY) (A.source i)) (tY i)
      (chartHomeomorph A tY h i)) x = A.coordinate i x := rfl

@[simp] theorem chartHomeomorph_symm_apply (h : Compatible A tY) (i : ι) (y : Y i) :
    (@Homeomorph.toEquiv (A.source i) (Y i)
      (@subspaceTopology T (atlasTopology A tY) (A.source i)) (tY i)
      (chartHomeomorph A tY h i)).symm y = (A.coordinate i).symm y := rfl

/-- Incoming continuity is exactly continuity of the actual local coordinate
maps on the open preimages of chart sources. The cover is only eliminated in
the proposition-valued open-cover continuity argument. -/
theorem continuous_to_atlas_iff (h : Compatible A tY)
    (hcover : ∀ x : T, ∃ i, x ∈ A.source i)
    {Z : Type z} (tZ : TopologicalSpace Z) (f : Z → T) :
    @Continuous Z T tZ (atlasTopology A tY) f ↔
      (∀ i, @IsOpen Z tZ (f ⁻¹' A.source i)) ∧
      (∀ i, @Continuous (f ⁻¹' A.source i) (Y i)
        (@subspaceTopology Z tZ (f ⁻¹' A.source i)) (tY i)
        (fun z => A.coordinate i ⟨f z.val, z.property⟩)) := by
  let : TopologicalSpace T := atlasTopology A tY
  let : TopologicalSpace Z := tZ
  constructor
  · intro hf
    refine ⟨fun i => hf.isOpen_preimage (A.source i) (isOpen_source A tY h i), ?_⟩
    intro i
    let : TopologicalSpace (Y i) := tY i
    let : TopologicalSpace (A.source i) := subspaceTopology (A.source i)
    let : TopologicalSpace (f ⁻¹' A.source i) := subspaceTopology (f ⁻¹' A.source i)
    have hr : Continuous (fun z : f ⁻¹' A.source i =>
        (⟨f z.val, z.property⟩ : A.source i)) :=
      (subspace_continuous_iff (A.source i) _).2
        (hf.comp (subspaceInclusion (f ⁻¹' A.source i)).continuous)
    exact (chartHomeomorph A tY h i).continuous.comp hr
  · rintro ⟨hopen, hc⟩
    apply (continuous_iff_on_open_cover (fun i => f ⁻¹' A.source i)
      hopen (fun z => hcover (f z)) f).2
    intro i
    let : TopologicalSpace (Y i) := tY i
    let : TopologicalSpace (f ⁻¹' A.source i) := subspaceTopology (f ⁻¹' A.source i)
    have hcomp := (continuous_param A tY i).comp (hc i)
    have heq : A.param i ∘ (fun z : f ⁻¹' A.source i =>
        A.coordinate i ⟨f z.val, z.property⟩) =
        (fun z : f ⁻¹' A.source i => f z.val) := by
      funext z
      exact A.param_coordinate i ⟨f z.val, z.property⟩
    exact heq ▸ hcomp

/-- The constructed topology is the unique topology for which all supplied
parameterizations are continuous and open, provided their sources cover. -/
theorem atlasTopology_unique
    (hcover : ∀ x : T, ∃ i, x ∈ A.source i) (t : TopologicalSpace T)
    (hc : ∀ i, @Continuous (Y i) T (tY i) t (A.param i))
    (ho : ∀ i, @IsOpenMap (Y i) T (tY i) t (A.param i)) :
    t = atlasTopology A tY := by
  apply TopologicalSpace.ext
  funext U
  apply propext
  constructor
  · intro hU i
    exact @Continuous.isOpen_preimage (Y i) T (tY i) t (A.param i) (hc i) U hU
  · intro hU
    let : TopologicalSpace T := t
    apply isOpen_of_open_neighborhoods
    intro x hx
    obtain ⟨i, hi⟩ := hcover x
    refine ⟨A.param i '' (A.param i ⁻¹' U), ho i _ (hU i), ?_, ?_⟩
    · refine ⟨A.coordinate i ⟨x, hi⟩, ?_, A.param_coordinate i ⟨x, hi⟩⟩
      change A.param i (A.coordinate i ⟨x, hi⟩) ∈ U
      rw [A.param_coordinate]
      exact hx
    · rintro z ⟨y, hy, rfl⟩
      exact hy

/-- The atlas topology is literally the final topology of the map from the
actual disjoint union of its chart models. -/
theorem atlasTopology_eq_coinduced_sumParam :
    atlasTopology A tY = coinducedTopology A.sumParam (coproductTopology tY) := by
  apply TopologicalSpace.ext
  funext U
  apply propext
  exact Iff.rfl

theorem continuous_sumParam :
    @Continuous (Sigma Y) T (coproductTopology tY) (atlasTopology A tY) A.sumParam :=
  @Continuous.mk (Sigma Y) T (coproductTopology tY) (atlasTopology A tY) A.sumParam
    (fun _ hU => hU)

/-- The disjoint-union parameterization is open; its proof uses only the
component of each image witness, not a component selected at every point. -/
theorem isOpenMap_sumParam (h : Compatible A tY) :
    @IsOpenMap (Sigma Y) T (coproductTopology tY) (atlasTopology A tY) A.sumParam := by
  intro U hU
  let : TopologicalSpace T := atlasTopology A tY
  apply isOpen_of_open_neighborhoods
  rintro x ⟨⟨i, y⟩, hy, rfl⟩
  refine ⟨A.param i '' (Sigma.mk i ⁻¹' U), isOpenMap_param A tY h i _ (hU i),
    ⟨y, hy, rfl⟩, ?_⟩
  rintro z ⟨q, hq, rfl⟩
  exact ⟨⟨i, q⟩, hq, rfl⟩

/-- An existential cover gives an actual continuous surjective open map from
the chart coproduct onto the total carrier. -/
theorem isOpenQuotientMap_sumParam (h : Compatible A tY)
    (hcover : ∀ x : T, ∃ i, x ∈ A.source i) :
    @IsOpenQuotientMap (Sigma Y) T (coproductTopology tY) (atlasTopology A tY)
      A.sumParam := by
  let : TopologicalSpace (Sigma Y) := coproductTopology tY
  let : TopologicalSpace T := atlasTopology A tY
  exact {
    surjective := A.sumParam_surjective hcover
    continuous := continuous_sumParam A tY
    isOpenMap := isOpenMap_sumParam A tY h }

end Lee.Topology.ChoiceFree.OpenAtlas
end -- Close the original anonymous public section.
end LeeChoiceFreePart101

/-! Part 102: Lee.Topology.ChoiceFreeFiberAtlas
Source SHA256: 37916d233eeb44f90cb62ed3668fc6b31d5d0b8a97501093ebd72d7f3e60e8fd
-/
section LeeChoiceFreePart102






/-!
# Choice-free topologies from supplied fiber coordinates

The total carrier is the actual dependent sum `Sigma F`. Local fiber
equivalences are supplied as data on base subsets. Their transition maps are
tested on ordinary intersections of base subsets. The resulting total topology,
native local homeomorphisms and projection are constructed without selecting a
chart at each point. All subspace and product topologies use the certified
Choice-free constructors.
-/

@[expose] public section
set_option autoImplicit false

namespace Lee.Topology.ChoiceFree.FiberAtlas

open Set

universe uI uB uF uZ uY

/-- Actual local fiber coordinates, with no selected chart for a base point. -/
structure ChartData (ι : Type uI) (B : Type uB) (F : B → Type uF)
    (Z : ι → Type uZ) where
  baseSet : ι → Set B
  coordinate : ∀ i (x : baseSet i), F x.val ≃ Z i

variable {ι : Type uI} {B : Type uB} {F : B → Type uF} {Z : ι → Type uZ}
  (A : ChartData ι B F Z)

namespace ChartData

/-- The actual part of the dependent sum lying over a chart's base set. -/
def source (i : ι) : Set (Sigma F) := {p | p.1 ∈ A.baseSet i}

/-- The explicit local trivialization as an equivalence of actual carriers. -/
def chartEquiv (i : ι) : A.source i ≃ (A.baseSet i × Z i) where
  toFun p := (⟨p.val.1, p.property⟩,
    A.coordinate i ⟨p.val.1, p.property⟩ p.val.2)
  invFun q := ⟨⟨q.1.val, (A.coordinate i q.1).symm q.2⟩, q.1.property⟩
  left_inv := by
    rintro ⟨⟨x, v⟩, hx⟩
    apply Subtype.ext
    exact congrArg (Sigma.mk x) ((A.coordinate i ⟨x, hx⟩).symm_apply_apply v)
  right_inv := by
    rintro ⟨⟨x, hx⟩, z⟩
    exact Prod.ext rfl ((A.coordinate i ⟨x, hx⟩).apply_symm_apply z)

@[simp] theorem chartEquiv_apply (i : ι) (p : A.source i) :
    A.chartEquiv i p = (⟨p.val.1, p.property⟩,
      A.coordinate i ⟨p.val.1, p.property⟩ p.val.2) := rfl

@[simp] theorem chartEquiv_symm_apply_val (i : ι) (q : A.baseSet i × Z i) :
    ((A.chartEquiv i).symm q).val =
      ⟨q.1.val, (A.coordinate i q.1).symm q.2⟩ := rfl

/-- The total-space atlas supplied by the explicit local trivializations. -/
def toOpenAtlas : OpenAtlas.ChartData ι (Sigma F) (fun i => A.baseSet i × Z i) where
  source := A.source
  coordinate := A.chartEquiv

/-- Inverse chart parametrization into the actual total carrier. -/
def parameter (i : ι) (q : A.baseSet i × Z i) : Sigma F :=
  ⟨q.1.val, (A.coordinate i q.1).symm q.2⟩

@[simp] theorem toOpenAtlas_param (i : ι) (q : A.baseSet i × Z i) :
    A.toOpenAtlas.param i q = A.parameter i q := rfl

@[simp] theorem parameter_base (i : ι) (q : A.baseSet i × Z i) :
    (A.parameter i q).1 = q.1.val := rfl

/-- The local product topology, with the actual relative base topology. -/
@[instance_reducible]
def modelTopology (tB : TopologicalSpace B) (tZ : ∀ i, TopologicalSpace (Z i))
    (i : ι) : TopologicalSpace (A.baseSet i × Z i) :=
  productTopology (@subspaceTopology B tB (A.baseSet i)) (tZ i)

/-- The total topology is tested in every supplied local fiber chart. -/
@[instance_reducible]
def totalTopology (tB : TopologicalSpace B) (tZ : ∀ i, TopologicalSpace (Z i)) :
    TopologicalSpace (Sigma F) :=
  OpenAtlas.atlasTopology A.toOpenAtlas (A.modelTopology tB tZ)

/-- The fiber coordinate transition on the actual intersection of base sets. -/
def fiberTransition (i j : ι) (p : (A.baseSet i ∩ A.baseSet j : Set B) × Z i) : Z j :=
  A.coordinate j ⟨p.1.val, p.1.property.2⟩
    ((A.coordinate i ⟨p.1.val, p.1.property.1⟩).symm p.2)

end ChartData

/-- Primitive compatibility of supplied fiber coordinates. -/
structure Compatible (tB : TopologicalSpace B) (tZ : ∀ i, TopologicalSpace (Z i)) : Prop where
  base_open : ∀ i, @IsOpen B tB (A.baseSet i)
  transition_continuous : ∀ i j,
    @Continuous ((A.baseSet i ∩ A.baseSet j : Set B) × Z i) (Z j)
      (productTopology (@subspaceTopology B tB (A.baseSet i ∩ A.baseSet j)) (tZ i))
      (tZ j) (A.fiberTransition i j)

namespace ChartData

/-- Coordinate overlap points expressed over the common base intersection. -/
def overlapToBase (i j : ι) (p : A.toOpenAtlas.overlap i j) :
    (A.baseSet i ∩ A.baseSet j : Set B) × Z i :=
  (⟨p.val.1.val, ⟨p.val.1.property, p.property⟩⟩, p.val.2)

@[simp] theorem overlapToBase_apply (i j : ι) (p : A.toOpenAtlas.overlap i j) :
    A.overlapToBase i j p =
      (⟨p.val.1.val, ⟨p.val.1.property, p.property⟩⟩, p.val.2) := rfl

@[simp] theorem toOpenAtlas_transition (i j : ι) (p : A.toOpenAtlas.overlap i j) :
    A.toOpenAtlas.transition i j p =
      (⟨p.val.1.val, p.property⟩,
        A.fiberTransition i j (A.overlapToBase i j p)) := rfl

local instance instFiberAtlasSubspace {X : Type*} [TopologicalSpace X] (S : Set X) :
    TopologicalSpace S := subspaceTopology S

local instance instFiberAtlasProduct {X Y : Type*} [tX : TopologicalSpace X]
    [tY : TopologicalSpace Y] : TopologicalSpace (X × Y) := productTopology tX tY

/-- The overlap reparametrization is continuous without any transition premise. -/
theorem continuous_overlapToBase (tB : TopologicalSpace B)
    (tZ : ∀ i, TopologicalSpace (Z i)) (i j : ι) :
    @Continuous (A.toOpenAtlas.overlap i j) ((A.baseSet i ∩ A.baseSet j : Set B) × Z i)
      (@subspaceTopology (A.baseSet i × Z i) (A.modelTopology tB tZ i)
        (A.toOpenAtlas.overlap i j))
      (productTopology (@subspaceTopology B tB (A.baseSet i ∩ A.baseSet j)) (tZ i))
      (A.overlapToBase i j) := by
  let : TopologicalSpace B := tB
  let : TopologicalSpace (Z i) := tZ i
  apply continuous_product_pair
  · apply (subspace_continuous_iff (A.baseSet i ∩ A.baseSet j) _).2
    exact (subspaceInclusion (A.baseSet i)).continuous.comp
      (continuous_product_fst.comp
        (subspaceInclusion (A.toOpenAtlas.overlap i j)).continuous)
  · exact continuous_product_snd.comp
      (subspaceInclusion (A.toOpenAtlas.overlap i j)).continuous

/-- Open base sets and continuous fiber transitions give genuine atlas compatibility. -/
theorem toOpenAtlas_compatible (tB : TopologicalSpace B)
    (tZ : ∀ i, TopologicalSpace (Z i)) (h : Compatible A tB tZ) :
    OpenAtlas.Compatible A.toOpenAtlas (A.modelTopology tB tZ) := by
  constructor
  · intro i j
    let : TopologicalSpace B := tB
    let : TopologicalSpace (Z i) := tZ i
    exact ((subspaceInclusion (A.baseSet i)).continuous.comp
      continuous_product_fst).isOpen_preimage (A.baseSet j) (h.base_open j)
  · intro i j
    let : TopologicalSpace B := tB
    let : TopologicalSpace (Z i) := tZ i
    let : TopologicalSpace (Z j) := tZ j
    change Continuous (fun p : A.toOpenAtlas.overlap i j =>
      ((⟨p.val.1.val, p.property⟩ : A.baseSet j),
        A.fiberTransition i j (A.overlapToBase i j p)))
    apply continuous_product_pair
    · apply (subspace_continuous_iff (A.baseSet j) _).2
      exact (subspaceInclusion (A.baseSet i)).continuous.comp
        (continuous_product_fst.comp
          (subspaceInclusion (A.toOpenAtlas.overlap i j)).continuous)
    · exact (h.transition_continuous i j).comp (A.continuous_overlapToBase tB tZ i j)

/-- Projection from the constructed total space is continuous, even before
assuming transition compatibility or coverage. -/
theorem continuous_projection (tB : TopologicalSpace B)
    (tZ : ∀ i, TopologicalSpace (Z i)) :
    @Continuous (Sigma F) B (A.totalTopology tB tZ) tB Sigma.fst := by
  let : TopologicalSpace B := tB
  refine @Continuous.mk (Sigma F) B (A.totalTopology tB tZ) tB Sigma.fst ?_
  intro U hU i
  let : TopologicalSpace (Z i) := tZ i
  exact ((subspaceInclusion (A.baseSet i)).continuous.comp
    continuous_product_fst).isOpen_preimage U hU

/-- The actual bundled total-space projection. -/
def projectionContinuousMap (tB : TopologicalSpace B)
    (tZ : ∀ i, TopologicalSpace (Z i)) :
    @ContinuousMap (Sigma F) B (A.totalTopology tB tZ) tB :=
  @ContinuousMap.mk (Sigma F) B (A.totalTopology tB tZ) tB
    Sigma.fst (A.continuous_projection tB tZ)

@[simp] theorem projectionContinuousMap_apply (tB : TopologicalSpace B)
    (tZ : ∀ i, TopologicalSpace (Z i)) (p : Sigma F) :
    A.projectionContinuousMap tB tZ p = p.1 := rfl

/-- The supplied local trivializations are actual native homeomorphisms. -/
def chartHomeomorph (tB : TopologicalSpace B)
    (tZ : ∀ i, TopologicalSpace (Z i)) (h : Compatible A tB tZ) (i : ι) :
    @Homeomorph (A.source i) (A.baseSet i × Z i)
      (@subspaceTopology (Sigma F) (A.totalTopology tB tZ) (A.source i))
      (A.modelTopology tB tZ i) :=
  OpenAtlas.chartHomeomorph A.toOpenAtlas (A.modelTopology tB tZ)
    (A.toOpenAtlas_compatible tB tZ h) i

@[simp] theorem chartHomeomorph_apply (tB : TopologicalSpace B)
    (tZ : ∀ i, TopologicalSpace (Z i)) (h : Compatible A tB tZ) (i : ι)
    (p : A.source i) :
    (@Homeomorph.toEquiv (A.source i) (A.baseSet i × Z i)
      (@subspaceTopology (Sigma F) (A.totalTopology tB tZ) (A.source i))
      (A.modelTopology tB tZ i) (A.chartHomeomorph tB tZ h i)) p =
        A.chartEquiv i p := rfl

@[simp] theorem chartHomeomorph_symm_apply (tB : TopologicalSpace B)
    (tZ : ∀ i, TopologicalSpace (Z i)) (h : Compatible A tB tZ) (i : ι)
    (p : A.baseSet i × Z i) :
    (@Homeomorph.toEquiv (A.source i) (A.baseSet i × Z i)
      (@subspaceTopology (Sigma F) (A.totalTopology tB tZ) (A.source i))
      (A.modelTopology tB tZ i) (A.chartHomeomorph tB tZ h i)).symm p =
        (A.chartEquiv i).symm p := rfl

/-- Each chart's total-space source is open in the constructed topology. -/
theorem isOpen_source (tB : TopologicalSpace B)
    (tZ : ∀ i, TopologicalSpace (Z i)) (h : Compatible A tB tZ) (i : ι) :
    @IsOpen (Sigma F) (A.totalTopology tB tZ) (A.source i) :=
  OpenAtlas.isOpen_source A.toOpenAtlas (A.modelTopology tB tZ)
    (A.toOpenAtlas_compatible tB tZ h) i

/-- A base cover gives a total-space cover without selecting any chart. -/
theorem source_cover (hcover : ∀ x, ∃ i, x ∈ A.baseSet i) :
    ∀ p : Sigma F, ∃ i, p ∈ A.source i := by
  intro p
  exact hcover p.1

/-- Projection is open for an open base cover. No model point is chosen:
the membership witness in a projected set supplies the required fiber point. -/
theorem isOpenMap_projection (tB : TopologicalSpace B)
    (tZ : ∀ i, TopologicalSpace (Z i))
    (hopen : ∀ i, @IsOpen B tB (A.baseSet i))
    (hcover : ∀ x, ∃ i, x ∈ A.baseSet i) :
    @IsOpenMap (Sigma F) B (A.totalTopology tB tZ) tB Sigma.fst := by
  let : TopologicalSpace B := tB
  intro S hS
  apply isOpen_of_open_neighborhoods
  rintro x ⟨p, hp, rfl⟩
  obtain ⟨i, hi⟩ := hcover p.1
  let : TopologicalSpace (Z i) := tZ i
  let Q : Set (A.baseSet i) := Prod.fst '' (A.parameter i ⁻¹' S)
  have hQ : IsOpen Q := isOpenMap_product_fst _ (hS i)
  have hV : IsOpen (Subtype.val '' Q) :=
    isOpenMap_subspaceInclusion (A.baseSet i) (hopen i) Q hQ
  refine ⟨Subtype.val '' Q, hV, ?_, ?_⟩
  · refine ⟨⟨p.1, hi⟩, ?_, rfl⟩
    refine ⟨(⟨p.1, hi⟩, A.coordinate i ⟨p.1, hi⟩ p.2), ?_, rfl⟩
    change Sigma.mk p.1 ((A.coordinate i ⟨p.1, hi⟩).symm
      (A.coordinate i ⟨p.1, hi⟩ p.2)) ∈ S
    rw [(A.coordinate i ⟨p.1, hi⟩).symm_apply_apply]
    exact hp
  · rintro y ⟨q, ⟨r, hr, hrq⟩, hqy⟩
    refine ⟨A.parameter i r, hr, ?_⟩
    exact (congrArg Subtype.val hrq).trans hqy

/-- Nonempty models and a cover imply surjectivity of projection. The
existence proofs are eliminated only inside the proposition of surjectivity. -/
theorem projection_surjective (hcover : ∀ x, ∃ i, x ∈ A.baseSet i)
    (hne : ∀ i, Nonempty (Z i)) : Function.Surjective (Sigma.fst : Sigma F → B) := by
  intro x
  obtain ⟨i, hi⟩ := hcover x
  obtain ⟨z⟩ := hne i
  exact ⟨A.parameter i (⟨x, hi⟩, z), rfl⟩

/-- With nonempty models the projection is a native open quotient map. -/
theorem isOpenQuotientMap_projection (tB : TopologicalSpace B)
    (tZ : ∀ i, TopologicalSpace (Z i))
    (hopen : ∀ i, @IsOpen B tB (A.baseSet i))
    (hcover : ∀ x, ∃ i, x ∈ A.baseSet i)
    (hne : ∀ i, Nonempty (Z i)) :
    @IsOpenQuotientMap (Sigma F) B (A.totalTopology tB tZ) tB Sigma.fst := by
  let : TopologicalSpace (Sigma F) := A.totalTopology tB tZ
  let : TopologicalSpace B := tB
  exact {
    surjective := A.projection_surjective hcover hne
    continuous := A.continuous_projection tB tZ
    isOpenMap := A.isOpenMap_projection tB tZ hopen hcover }

end ChartData

end Lee.Topology.ChoiceFree.FiberAtlas
end -- Close the original anonymous public section.
end LeeChoiceFreePart102

/-! Part 103: Lee.Topology.ChoiceFreeFiberAtlasSections
Source SHA256: 711e415fd11ed63c1b2030febb894f06f933f8249716d18812a4d95deddcf2c4
-/
section LeeChoiceFreePart103




/-!
# Fibers and sections of the constructed total space

Each actual fiber carries its induced topology from the dependent-sum total
space. A supplied chart containing its base point identifies that fiber with
the chart model by a native homeomorphism. Continuity of an already supplied
map into the total space is characterized by its base map and all local fiber
coordinate maps. The section criterion is a specialization. No chart is
selected and no global section is extracted from merely existential values.
-/

@[expose] public section
set_option autoImplicit false

namespace Lee.Topology.ChoiceFree.FiberAtlas

open Set

universe uI uB uF uZ uX uY

variable {ι : Type uI} {B : Type uB} {F : B → Type uF} {Z : ι → Type uZ}
  (A : ChartData ι B F Z)

namespace ChartData

local instance instFiberSectionsSubspace {X : Type*} [TopologicalSpace X] (S : Set X) :
    TopologicalSpace S := subspaceTopology S

local instance instFiberSectionsProduct {X Y : Type*} [tX : TopologicalSpace X]
    [tY : TopologicalSpace Y] : TopologicalSpace (X × Y) := productTopology tX tY

/-- The actual fiber topology induced by inclusion into the constructed total space. -/
@[instance_reducible]
def fiberTopology (tB : TopologicalSpace B) (tZ : ∀ i, TopologicalSpace (Z i))
    (x : B) : TopologicalSpace (F x) :=
  inducedTopology (Sigma.mk x) (A.totalTopology tB tZ)

/-- Actual fiber inclusion is continuous for its induced topology. -/
theorem continuous_fiberInclusion (tB : TopologicalSpace B)
    (tZ : ∀ i, TopologicalSpace (Z i)) (x : B) :
    @Continuous (F x) (Sigma F) (A.fiberTopology tB tZ x)
      (A.totalTopology tB tZ) (Sigma.mk x) :=
  continuous_induced (Sigma.mk x) (A.totalTopology tB tZ)

/-- Every supplied chart at a point identifies the actual induced fiber with
its model by exactly the supplied equivalence. -/
def fiberHomeomorph (tB : TopologicalSpace B)
    (tZ : ∀ i, TopologicalSpace (Z i)) (h : Compatible A tB tZ)
    (i : ι) (x : A.baseSet i) :
    @Homeomorph (F x.val) (Z i) (A.fiberTopology tB tZ x.val) (tZ i) := by
  letI : TopologicalSpace B := tB
  letI : TopologicalSpace (Z i) := tZ i
  letI : TopologicalSpace (Sigma F) := A.totalTopology tB tZ
  letI : TopologicalSpace (F x.val) := A.fiberTopology tB tZ x.val
  refine { toEquiv := A.coordinate i x, continuous_toFun := ?_, continuous_invFun := ?_ }
  · have hlift : Continuous (fun v : F x.val =>
        (⟨Sigma.mk x.val v, x.property⟩ : A.source i)) :=
      (subspace_continuous_iff (A.source i) _).2
        (A.continuous_fiberInclusion tB tZ x.val)
    exact continuous_product_snd.comp ((A.chartHomeomorph tB tZ h i).continuous.comp hlift)
  · apply (continuous_to_induced_iff (Sigma.mk x.val) (A.coordinate i x).symm
      (A.totalTopology tB tZ) (tZ i)).2
    exact (OpenAtlas.continuous_param A.toOpenAtlas (A.modelTopology tB tZ) i).comp
      (continuous_product_pair (fun _ : Z i => x) id (continuous_constant x)
        (@Continuous.mk (Z i) (Z i) (tZ i) (tZ i) id (fun _ hU => hU)))

@[simp] theorem fiberHomeomorph_apply (tB : TopologicalSpace B)
    (tZ : ∀ i, TopologicalSpace (Z i)) (h : Compatible A tB tZ)
    (i : ι) (x : A.baseSet i) (v : F x.val) :
    (@Homeomorph.toEquiv (F x.val) (Z i) (A.fiberTopology tB tZ x.val) (tZ i)
      (A.fiberHomeomorph tB tZ h i x)) v = A.coordinate i x v := rfl

@[simp] theorem fiberHomeomorph_symm_apply (tB : TopologicalSpace B)
    (tZ : ∀ i, TopologicalSpace (Z i)) (h : Compatible A tB tZ)
    (i : ι) (x : A.baseSet i) (z : Z i) :
    (@Homeomorph.toEquiv (F x.val) (Z i) (A.fiberTopology tB tZ x.val) (tZ i)
      (A.fiberHomeomorph tB tZ h i x)).symm z = (A.coordinate i x).symm z := rfl

/-- The fiber topology is exactly the topology induced by any supplied local
fiber coordinate equivalence at its base point. -/
theorem fiberTopology_eq_induced_coordinate (tB : TopologicalSpace B)
    (tZ : ∀ i, TopologicalSpace (Z i)) (h : Compatible A tB tZ)
    (i : ι) (x : A.baseSet i) :
    A.fiberTopology tB tZ x.val = inducedTopology (A.coordinate i x) (tZ i) := by
  let : TopologicalSpace (F x.val) := A.fiberTopology tB tZ x.val
  let : TopologicalSpace (Z i) := tZ i
  apply topology_eq_of_continuous_id
  · exact (continuous_to_induced_iff (A.coordinate i x) id
      (tZ i) (A.fiberTopology tB tZ x.val)).2
      (A.fiberHomeomorph tB tZ h i x).continuous
  · refine @Continuous.mk (F x.val) (F x.val)
      (inducedTopology (A.coordinate i x) (tZ i)) (A.fiberTopology tB tZ x.val)
      id ?_
    intro U hU
    refine ⟨(A.coordinate i x).symm ⁻¹' U,
      (A.fiberHomeomorph tB tZ h i x).symm.continuous.isOpen_preimage U hU, ?_⟩
    apply Set.ext
    intro v
    change (A.coordinate i x).symm (A.coordinate i x v) ∈ U ↔ v ∈ U
    rw [(A.coordinate i x).symm_apply_apply]

/-- The exact domain on which a given total-space map has chart coordinates. -/
def mapDomain {X : Type uX} (f : X → Sigma F) (i : ι) : Set X :=
  {x | (f x).1 ∈ A.baseSet i}

/-- The actual local fiber coordinates of a supplied total-space map. -/
def mapCoordinate {X : Type uX} (f : X → Sigma F) (i : ι)
    (x : A.mapDomain f i) : Z i :=
  A.coordinate i ⟨(f x.val).1, x.property⟩ (f x.val).2

/-- Continuity into the total space is equivalent to continuity of the base
map and every local fiber-coordinate map. Coverage remains only propositional. -/
theorem continuous_into_total_iff {X : Type uX} (tX : TopologicalSpace X)
    (tB : TopologicalSpace B) (tZ : ∀ i, TopologicalSpace (Z i))
    (h : Compatible A tB tZ) (hcover : ∀ x, ∃ i, x ∈ A.baseSet i)
    (f : X → Sigma F) :
    @Continuous X (Sigma F) tX (A.totalTopology tB tZ) f ↔
      @Continuous X B tX tB (fun x => (f x).1) ∧
      ∀ i, @Continuous (A.mapDomain f i) (Z i)
        (@subspaceTopology X tX (A.mapDomain f i)) (tZ i) (A.mapCoordinate f i) := by
  let : TopologicalSpace X := tX
  let : TopologicalSpace B := tB
  let : TopologicalSpace (Sigma F) := A.totalTopology tB tZ
  constructor
  · intro hf
    refine ⟨(A.continuous_projection tB tZ).comp hf, ?_⟩
    intro i
    let : TopologicalSpace (Z i) := tZ i
    have hlift : Continuous (fun x : A.mapDomain f i =>
        (⟨f x.val, x.property⟩ : A.source i)) :=
      (subspace_continuous_iff (A.source i) _).2
        (hf.comp (subspaceInclusion (A.mapDomain f i)).continuous)
    exact continuous_product_snd.comp ((A.chartHomeomorph tB tZ h i).continuous.comp hlift)
  · rintro ⟨hbase, hcoord⟩
    have hopen : ∀ i, IsOpen (A.mapDomain f i) :=
      fun i => hbase.isOpen_preimage (A.baseSet i) (h.base_open i)
    have hcov : ∀ x : X, ∃ i, x ∈ A.mapDomain f i := fun x => hcover (f x).1
    apply (continuous_iff_on_open_cover (A.mapDomain f) hopen hcov f).2
    intro i
    let : TopologicalSpace (Z i) := tZ i
    let g : A.mapDomain f i → A.baseSet i := fun x => ⟨(f x.val).1, x.property⟩
    have hg : Continuous g :=
      (subspace_continuous_iff (A.baseSet i) _).2
        (hbase.comp (subspaceInclusion (A.mapDomain f i)).continuous)
    have hp := (OpenAtlas.continuous_param A.toOpenAtlas (A.modelTopology tB tZ) i).comp
      (continuous_product_pair g (A.mapCoordinate f i) hg (hcoord i))
    have heq : (fun x : A.mapDomain f i =>
        A.toOpenAtlas.param i (g x, A.mapCoordinate f i x)) =
        (fun x : A.mapDomain f i => f x.val) := by
      funext x
      exact congrArg (Sigma.mk (f x.val).1)
        ((A.coordinate i ⟨(f x.val).1, x.property⟩).symm_apply_apply (f x.val).2)
    change Continuous (fun x : A.mapDomain f i =>
      A.toOpenAtlas.param i (g x, A.mapCoordinate f i x)) at hp
    rw [heq] at hp
    exact hp

/-- The total-space map attached to an actual supplied dependent section. -/
def sectionMap (_A : ChartData ι B F Z) (s : ∀ x, F x) (x : B) : Sigma F := ⟨x, s x⟩

@[simp] theorem sectionMap_base (s : ∀ x, F x) (x : B) :
    (A.sectionMap s x).1 = x := rfl

/-- The local coefficient function of a supplied dependent section. -/
def sectionCoordinate (s : ∀ x, F x) (i : ι) (x : A.baseSet i) : Z i :=
  A.coordinate i x (s x.val)

/-- A supplied section is continuous exactly when all its local coefficient
functions are continuous. No local values are glued by selecting indices. -/
theorem continuous_section_iff (tB : TopologicalSpace B)
    (tZ : ∀ i, TopologicalSpace (Z i)) (h : Compatible A tB tZ)
    (hcover : ∀ x, ∃ i, x ∈ A.baseSet i) (s : ∀ x, F x) :
    @Continuous B (Sigma F) tB (A.totalTopology tB tZ) (A.sectionMap s) ↔
      ∀ i, @Continuous (A.baseSet i) (Z i)
        (@subspaceTopology B tB (A.baseSet i)) (tZ i) (A.sectionCoordinate s i) := by
  constructor
  · intro hs
    exact ((A.continuous_into_total_iff tB tB tZ h hcover (A.sectionMap s)).1 hs).2
  · intro hs
    apply (A.continuous_into_total_iff tB tB tZ h hcover (A.sectionMap s)).2
    exact ⟨@Continuous.mk B B tB tB id (fun _ hU => hU), hs⟩

/-- A native continuous map constructed from the actual section and its local
coefficient continuity proofs. -/
def sectionContinuousMap (tB : TopologicalSpace B)
    (tZ : ∀ i, TopologicalSpace (Z i)) (h : Compatible A tB tZ)
    (hcover : ∀ x, ∃ i, x ∈ A.baseSet i) (s : ∀ x, F x)
    (hs : ∀ i, @Continuous (A.baseSet i) (Z i)
      (@subspaceTopology B tB (A.baseSet i)) (tZ i) (A.sectionCoordinate s i)) :
    @ContinuousMap B (Sigma F) tB (A.totalTopology tB tZ) :=
  @ContinuousMap.mk B (Sigma F) tB (A.totalTopology tB tZ)
    (A.sectionMap s) ((A.continuous_section_iff tB tZ h hcover s).2 hs)

@[simp] theorem sectionContinuousMap_apply (tB : TopologicalSpace B)
    (tZ : ∀ i, TopologicalSpace (Z i)) (h : Compatible A tB tZ)
    (hcover : ∀ x, ∃ i, x ∈ A.baseSet i) (s : ∀ x, F x)
    (hs : ∀ i, @Continuous (A.baseSet i) (Z i)
      (@subspaceTopology B tB (A.baseSet i)) (tZ i) (A.sectionCoordinate s i))
    (x : B) : A.sectionContinuousMap tB tZ h hcover s hs x = ⟨x, s x⟩ := rfl

/-- The constructed continuous section has the exact right-inverse equation. -/
theorem projection_comp_sectionContinuousMap (tB : TopologicalSpace B)
    (tZ : ∀ i, TopologicalSpace (Z i)) (h : Compatible A tB tZ)
    (hcover : ∀ x, ∃ i, x ∈ A.baseSet i) (s : ∀ x, F x)
    (hs : ∀ i, @Continuous (A.baseSet i) (Z i)
      (@subspaceTopology B tB (A.baseSet i)) (tZ i) (A.sectionCoordinate s i)) :
    (fun x => A.projectionContinuousMap tB tZ
      (A.sectionContinuousMap tB tZ h hcover s hs x)) = id := rfl

end ChartData

end Lee.Topology.ChoiceFree.FiberAtlas
end -- Close the original anonymous public section.
end LeeChoiceFreePart103

/-! Part 104: Lee.LinearAlgebra.ChoiceFreeDependentExteriorTransitions
Source SHA256: 97e68c2a04e45829001994715e7b1c2dd730f55226ac94bd89e7d8fe41f4cd0b
-/
section LeeChoiceFreePart104




/-!
# Exterior coordinate transitions for dependent vector-space carriers

The vector spaces themselves may vary with the parameter. Supplied local frames
and supplied linear maps are retained pointwise, while the output coefficient
spaces have fixed increasing-index carriers. The actual minor formula therefore
proves continuity from the scalar matrix entries without a topology on the family
of vector spaces and without selecting a frame, vector, or inverse.

The resulting total maps are native homeomorphisms with the actual algebraic
inverses. They are the coordinate-transition ingredient for exterior bundles
whose fibers are genuinely dependent types, rather than one fixed vector space.
-/

@[expose] public section
set_option autoImplicit false
namespace Lee.ChoiceFree.ExteriorBasis

open IncreasingIndices Exterior
open Lee.Topology.ChoiceFree

variable {X R W : Type*} {U V Z : X → Type*}

local instance instDependentExteriorCoefficientTopology {n k : Nat}
    [tW : TopologicalSpace W] : TopologicalSpace (Index n k → W) :=
  coefficientTopology n k tW

local instance instDependentExteriorTotalTopology {n k : Nat}
    [tX : TopologicalSpace X] [tW : TopologicalSpace W] :
    TopologicalSpace (X × (Index n k → W)) := coefficientTotalTopology n k tX tW

variable [Field R] [TopologicalSpace X] [TopologicalSpace R]
  [∀ x, AddCommGroup (U x)] [∀ x, Module R (U x)]
  [∀ x, AddCommGroup (V x)] [∀ x, Module R (V x)]
  [∀ x, AddCommGroup (Z x)] [∀ x, Module R (Z x)]
  [AddCommGroup W] [Module R W] [TopologicalSpace W]

variable (hadd : JointNeighborhoodContinuous (fun a b : R => a + b))
  (hmul : JointNeighborhoodContinuous (fun a b : R => a * b))
  (hWadd : JointNeighborhoodContinuous (fun a b : W => a + b))
  (hsmul : JointNeighborhoodContinuous (fun a : R => fun w : W => a • w))

include hadd hmul

/-- Actual pullback minors are continuous for dependent vector-space carriers.
Only the scalar matrix entries enter the finite determinant proof. -/
theorem continuous_dependentPullbackMinor {m n k : Nat}
    (E : (x : X) → U x ≃ₗ[R] (Fin m → R))
    (F : (x : X) → V x ≃ₗ[R] (Fin n → R))
    (L : (x : X) → U x →ₗ[R] V x)
    (hA : ∀ i j, Continuous (fun x => linearCoordinateMatrix (E x) (F x) (L x) i j))
    (I : Index n k) (J : Index m k) :
    Continuous (fun x => pullbackMinor (E x) (F x) (L x) I J) :=
  continuous_compoundMatrix_entry hadd hmul _ hA I J

variable [CharZero R]

include hWadd hsmul

/-- The actual dependent coefficient pullback preserves continuity of each
coefficient, proved by its literal finite minor sum. -/
theorem continuous_dependentCoefficientPullback_apply {m n k : Nat}
    (E : (x : X) → U x ≃ₗ[R] (Fin m → R))
    (F : (x : X) → V x ≃ₗ[R] (Fin n → R))
    (L : (x : X) → U x →ₗ[R] V x)
    (hA : ∀ i j, Continuous (fun x => linearCoordinateMatrix (E x) (F x) (L x) i j))
    (c : X → Index n k → W) (hc : ∀ I, Continuous (fun x => c x I))
    (J : Index m k) :
    Continuous (fun x => coefficientPullback (E x) (F x) (L x) (c x) J) := by
  have h : Continuous (fun x => ((indexList n k).map fun I =>
      pullbackMinor (E x) (F x) (L x) I J • c x I).sum) := by
    apply continuous_list_sum hWadd
    intro I _
    exact continuous_binary_of_jointNeighborhoodContinuous hsmul
      (fun x => pullbackMinor (E x) (F x) (L x) I J) (fun x => c x I)
      (continuous_dependentPullbackMinor hadd hmul E F L hA I J) (hc I)
  simpa only [coefficientPullback_apply_minors] using h

/-- Continuous coefficients of dependent alternating forms remain continuous
after supplied dependent linear pullback. -/
theorem continuous_dependentCoefficients_pullback_apply {m n k : Nat}
    (E : (x : X) → U x ≃ₗ[R] (Fin m → R))
    (F : (x : X) → V x ≃ₗ[R] (Fin n → R))
    (L : (x : X) → U x →ₗ[R] V x)
    (hA : ∀ i j, Continuous (fun x => linearCoordinateMatrix (E x) (F x) (L x) i j))
    (a : (x : X) → (V x) [⋀^Fin k]→ₗ[R] W)
    (ha : ∀ I, Continuous (fun x => coefficientsWithValues (F x) (a x) I))
    (J : Index m k) :
    Continuous (fun x => coefficientsWithValues (E x)
      (pullbackAlternating (a x) (L x)) J) := by
  have h := continuous_dependentCoefficientPullback_apply hadd hmul hWadd hsmul E F L hA
    (fun x => coefficientsWithValues (F x) (a x)) ha J
  simpa only [coefficientPullback_coefficients] using h

/-- A change of supplied frames on a dependent vector-space family preserves
continuity coefficient by coefficient. -/
theorem continuous_dependentCoordinateChange_apply {m n k : Nat}
    (E : (x : X) → V x ≃ₗ[R] (Fin m → R))
    (F : (x : X) → V x ≃ₗ[R] (Fin n → R))
    (hA : ∀ i j, Continuous (fun x =>
      linearCoordinateMatrix (F x) (E x) (LinearMap.id : V x →ₗ[R] V x) i j))
    (c : X → Index m k → W) (hc : ∀ I, Continuous (fun x => c x I))
    (J : Index n k) :
    Continuous (fun x => coordinateChange (E x) (F x) (c x) J) := by
  change Continuous (fun x => coefficientPullback (F x) (E x)
    (LinearMap.id : V x →ₗ[R] V x) (c x) J)
  exact continuous_dependentCoefficientPullback_apply hadd hmul hWadd hsmul F E
    (fun _ => LinearMap.id) hA c hc J

/-- Actual dependent coefficient pullback is continuous as a whole family. -/
theorem continuous_dependentCoefficientPullback {m n k : Nat}
    (E : (x : X) → U x ≃ₗ[R] (Fin m → R))
    (F : (x : X) → V x ≃ₗ[R] (Fin n → R))
    (L : (x : X) → U x →ₗ[R] V x)
    (hA : ∀ i j, Continuous (fun x => linearCoordinateMatrix (E x) (F x) (L x) i j))
    (c : X → Index n k → W) (hc : Continuous c) :
    Continuous (fun x => coefficientPullback (E x) (F x) (L x) (c x)) := by
  apply (coefficient_continuous_iff _).2
  intro J
  exact continuous_dependentCoefficientPullback_apply hadd hmul hWadd hsmul E F L hA c
    ((coefficient_continuous_iff c).1 hc) J

/-- Actual dependent coordinate changes preserve continuous coefficient families. -/
theorem continuous_dependentCoordinateChange {m n k : Nat}
    (E : (x : X) → V x ≃ₗ[R] (Fin m → R))
    (F : (x : X) → V x ≃ₗ[R] (Fin n → R))
    (hA : ∀ i j, Continuous (fun x =>
      linearCoordinateMatrix (F x) (E x) (LinearMap.id : V x →ₗ[R] V x) i j))
    (c : X → Index m k → W) (hc : Continuous c) :
    Continuous (fun x => coordinateChange (E x) (F x) (c x)) := by
  apply (coefficient_continuous_iff _).2
  intro J
  exact continuous_dependentCoordinateChange_apply hadd hmul hWadd hsmul E F hA c
    ((coefficient_continuous_iff c).1 hc) J

/-- Pullback for dependent carriers is jointly continuous in the parameter and
the actual input coefficients. -/
theorem continuous_dependentCoefficientPullback_joint {m n k : Nat}
    (E : (x : X) → U x ≃ₗ[R] (Fin m → R))
    (F : (x : X) → V x ≃ₗ[R] (Fin n → R))
    (L : (x : X) → U x →ₗ[R] V x)
    (hA : ∀ i j, Continuous (fun x => linearCoordinateMatrix (E x) (F x) (L x) i j)) :
    Continuous (fun p : X × (Index n k → W) =>
      coefficientPullback (E p.1) (F p.1) (L p.1) p.2) := by
  exact continuous_dependentCoefficientPullback (X := X × (Index n k → W))
    (U := fun p => U p.1) (V := fun p => V p.1)
    hadd hmul hWadd hsmul
    (fun p => E p.1) (fun p => F p.1) (fun p => L p.1)
    (fun i j => (hA i j).comp continuous_coefficientTotal_base)
    Prod.snd continuous_coefficientTotal_coefficients

/-- Coordinate change for dependent carriers is jointly continuous. -/
theorem continuous_dependentCoordinateChange_joint {m n k : Nat}
    (E : (x : X) → V x ≃ₗ[R] (Fin m → R))
    (F : (x : X) → V x ≃ₗ[R] (Fin n → R))
    (hA : ∀ i j, Continuous (fun x =>
      linearCoordinateMatrix (F x) (E x) (LinearMap.id : V x →ₗ[R] V x) i j)) :
    Continuous (fun p : X × (Index m k → W) =>
      coordinateChange (E p.1) (F p.1) p.2) := by
  exact continuous_dependentCoordinateChange (X := X × (Index m k → W))
    (V := fun p => V p.1) hadd hmul hWadd hsmul
    (fun p => E p.1) (fun p => F p.1)
    (fun i j => (hA i j).comp continuous_coefficientTotal_base)
    Prod.snd continuous_coefficientTotal_coefficients

/-- The actual base-preserving total pullback map is continuous for dependent
domain and target vector-space carriers. -/
theorem continuous_dependentCoefficientPullback_total {m n k : Nat}
    (E : (x : X) → U x ≃ₗ[R] (Fin m → R))
    (F : (x : X) → V x ≃ₗ[R] (Fin n → R))
    (L : (x : X) → U x →ₗ[R] V x)
    (hA : ∀ i j, Continuous (fun x => linearCoordinateMatrix (E x) (F x) (L x) i j)) :
    Continuous (fun p : X × (Index n k → W) =>
      (p.1, coefficientPullback (E p.1) (F p.1) (L p.1) p.2)) :=
  continuous_product_pair _ _ continuous_coefficientTotal_base
    (continuous_dependentCoefficientPullback_joint hadd hmul hWadd hsmul E F L hA)

/-- The actual total coordinate transition for dependent carriers is continuous. -/
theorem continuous_dependentCoordinateChange_total {m n k : Nat}
    (E : (x : X) → V x ≃ₗ[R] (Fin m → R))
    (F : (x : X) → V x ≃ₗ[R] (Fin n → R))
    (hA : ∀ i j, Continuous (fun x =>
      linearCoordinateMatrix (F x) (E x) (LinearMap.id : V x →ₗ[R] V x) i j)) :
    Continuous (fun p : X × (Index m k → W) =>
      (p.1, coordinateChange (E p.1) (F p.1) p.2)) :=
  continuous_product_pair _ _ continuous_coefficientTotal_base
    (continuous_dependentCoordinateChange_joint hadd hmul hWadd hsmul E F hA)

/-- Dependent-carrier coefficient pullback bundled as a native continuous map. -/
def dependentCoefficientPullbackContinuousMap {m n k : Nat}
    (E : (x : X) → U x ≃ₗ[R] (Fin m → R))
    (F : (x : X) → V x ≃ₗ[R] (Fin n → R))
    (L : (x : X) → U x →ₗ[R] V x)
    (hA : ∀ i j, Continuous (fun x => linearCoordinateMatrix (E x) (F x) (L x) i j)) :
    C(X × (Index n k → W), Index m k → W) :=
  ⟨fun p => coefficientPullback (E p.1) (F p.1) (L p.1) p.2,
    continuous_dependentCoefficientPullback_joint hadd hmul hWadd hsmul E F L hA⟩

@[simp] theorem dependentCoefficientPullbackContinuousMap_apply {m n k : Nat}
    (E : (x : X) → U x ≃ₗ[R] (Fin m → R))
    (F : (x : X) → V x ≃ₗ[R] (Fin n → R))
    (L : (x : X) → U x →ₗ[R] V x)
    (hA : ∀ i j, Continuous (fun x => linearCoordinateMatrix (E x) (F x) (L x) i j))
    (p : X × (Index n k → W)) :
    dependentCoefficientPullbackContinuousMap hadd hmul hWadd hsmul E F L hA p =
      coefficientPullback (E p.1) (F p.1) (L p.1) p.2 := rfl

/-- Supplied dependent linear equivalences give an actual total homeomorphism;
its inverse is exactly the pullback of the supplied pointwise algebraic inverse. -/
def dependentCoefficientPullbackTotalHomeomorph {m n k : Nat}
    (E : (x : X) → U x ≃ₗ[R] (Fin m → R))
    (F : (x : X) → V x ≃ₗ[R] (Fin n → R))
    (L : (x : X) → U x ≃ₗ[R] V x)
    (hA : ∀ i j, Continuous (fun x =>
      linearCoordinateMatrix (E x) (F x) (L x).toLinearMap i j))
    (hB : ∀ i j, Continuous (fun x =>
      linearCoordinateMatrix (F x) (E x) (L x).symm.toLinearMap i j)) :
    (X × (Index n k → W)) ≃ₜ (X × (Index m k → W)) where
  toFun p := (p.1, coefficientPullback (E p.1) (F p.1) (L p.1).toLinearMap p.2)
  invFun p := (p.1, coefficientPullback (F p.1) (E p.1) (L p.1).symm.toLinearMap p.2)
  left_inv p := by
    apply Prod.ext
    · rfl
    · exact (coefficientPullbackEquiv (E p.1) (F p.1) (L p.1)).symm_apply_apply p.2
  right_inv p := by
    apply Prod.ext
    · rfl
    · exact (coefficientPullbackEquiv (E p.1) (F p.1) (L p.1)).apply_symm_apply p.2
  continuous_toFun := continuous_dependentCoefficientPullback_total hadd hmul hWadd hsmul
    E F (fun x => (L x).toLinearMap) hA
  continuous_invFun := continuous_dependentCoefficientPullback_total hadd hmul hWadd hsmul
    F E (fun x => (L x).symm.toLinearMap) hB

@[simp] theorem dependentCoefficientPullbackTotalHomeomorph_apply {m n k : Nat}
    (E : (x : X) → U x ≃ₗ[R] (Fin m → R))
    (F : (x : X) → V x ≃ₗ[R] (Fin n → R))
    (L : (x : X) → U x ≃ₗ[R] V x)
    (hA : ∀ i j, Continuous (fun x =>
      linearCoordinateMatrix (E x) (F x) (L x).toLinearMap i j))
    (hB : ∀ i j, Continuous (fun x =>
      linearCoordinateMatrix (F x) (E x) (L x).symm.toLinearMap i j))
    (p : X × (Index n k → W)) :
    dependentCoefficientPullbackTotalHomeomorph hadd hmul hWadd hsmul E F L hA hB p =
      (p.1, coefficientPullback (E p.1) (F p.1) (L p.1).toLinearMap p.2) := rfl

@[simp] theorem dependentCoefficientPullbackTotalHomeomorph_symm_apply {m n k : Nat}
    (E : (x : X) → U x ≃ₗ[R] (Fin m → R))
    (F : (x : X) → V x ≃ₗ[R] (Fin n → R))
    (L : (x : X) → U x ≃ₗ[R] V x)
    (hA : ∀ i j, Continuous (fun x =>
      linearCoordinateMatrix (E x) (F x) (L x).toLinearMap i j))
    (hB : ∀ i j, Continuous (fun x =>
      linearCoordinateMatrix (F x) (E x) (L x).symm.toLinearMap i j))
    (p : X × (Index m k → W)) :
    (dependentCoefficientPullbackTotalHomeomorph hadd hmul hWadd hsmul E F L hA hB).symm p =
      (p.1, coefficientPullback (F p.1) (E p.1) (L p.1).symm.toLinearMap p.2) := rfl

theorem dependentCoefficientPullbackTotalHomeomorph_base {m n k : Nat}
    (E : (x : X) → U x ≃ₗ[R] (Fin m → R))
    (F : (x : X) → V x ≃ₗ[R] (Fin n → R))
    (L : (x : X) → U x ≃ₗ[R] V x)
    (hA : ∀ i j, Continuous (fun x =>
      linearCoordinateMatrix (E x) (F x) (L x).toLinearMap i j))
    (hB : ∀ i j, Continuous (fun x =>
      linearCoordinateMatrix (F x) (E x) (L x).symm.toLinearMap i j))
    (p : X × (Index n k → W)) :
    (dependentCoefficientPullbackTotalHomeomorph hadd hmul hWadd hsmul E F L hA hB p).1 =
      p.1 := rfl

/-- Inverting the bundled homeomorphism retains the supplied inverse family. -/
theorem dependentCoefficientPullbackTotalHomeomorph_symm {m n k : Nat}
    (E : (x : X) → U x ≃ₗ[R] (Fin m → R))
    (F : (x : X) → V x ≃ₗ[R] (Fin n → R))
    (L : (x : X) → U x ≃ₗ[R] V x)
    (hA : ∀ i j, Continuous (fun x =>
      linearCoordinateMatrix (E x) (F x) (L x).toLinearMap i j))
    (hB : ∀ i j, Continuous (fun x =>
      linearCoordinateMatrix (F x) (E x) (L x).symm.toLinearMap i j)) :
    (dependentCoefficientPullbackTotalHomeomorph (k := k)
      hadd hmul hWadd hsmul E F L hA hB).symm =
      dependentCoefficientPullbackTotalHomeomorph hadd hmul hWadd hsmul F E
        (fun x => (L x).symm) hB hA := by
  apply Homeomorph.ext
  intro p
  rfl

/-- Actual coordinate change on the total coefficient spaces of a dependent
family, with continuous scalar transition entries in both directions. -/
def dependentCoordinateTotalHomeomorph {m n k : Nat}
    (E : (x : X) → V x ≃ₗ[R] (Fin m → R))
    (F : (x : X) → V x ≃ₗ[R] (Fin n → R))
    (hEF : ∀ i j, Continuous (fun x =>
      linearCoordinateMatrix (F x) (E x) (LinearMap.id : V x →ₗ[R] V x) i j))
    (hFE : ∀ i j, Continuous (fun x =>
      linearCoordinateMatrix (E x) (F x) (LinearMap.id : V x →ₗ[R] V x) i j)) :
    (X × (Index m k → W)) ≃ₜ (X × (Index n k → W)) :=
  dependentCoefficientPullbackTotalHomeomorph hadd hmul hWadd hsmul F E
    (fun x => LinearEquiv.refl R (V x)) hEF hFE

@[simp] theorem dependentCoordinateTotalHomeomorph_apply {m n k : Nat}
    (E : (x : X) → V x ≃ₗ[R] (Fin m → R))
    (F : (x : X) → V x ≃ₗ[R] (Fin n → R))
    (hEF : ∀ i j, Continuous (fun x =>
      linearCoordinateMatrix (F x) (E x) (LinearMap.id : V x →ₗ[R] V x) i j))
    (hFE : ∀ i j, Continuous (fun x =>
      linearCoordinateMatrix (E x) (F x) (LinearMap.id : V x →ₗ[R] V x) i j))
    (p : X × (Index m k → W)) :
    dependentCoordinateTotalHomeomorph hadd hmul hWadd hsmul E F hEF hFE p =
      (p.1, coordinateChange (E p.1) (F p.1) p.2) := rfl

@[simp] theorem dependentCoordinateTotalHomeomorph_symm_apply {m n k : Nat}
    (E : (x : X) → V x ≃ₗ[R] (Fin m → R))
    (F : (x : X) → V x ≃ₗ[R] (Fin n → R))
    (hEF : ∀ i j, Continuous (fun x =>
      linearCoordinateMatrix (F x) (E x) (LinearMap.id : V x →ₗ[R] V x) i j))
    (hFE : ∀ i j, Continuous (fun x =>
      linearCoordinateMatrix (E x) (F x) (LinearMap.id : V x →ₗ[R] V x) i j))
    (p : X × (Index n k → W)) :
    (dependentCoordinateTotalHomeomorph hadd hmul hWadd hsmul E F hEF hFE).symm p =
      (p.1, coordinateChange (F p.1) (E p.1) p.2) := rfl

theorem dependentCoordinateTotalHomeomorph_base {m n k : Nat}
    (E : (x : X) → V x ≃ₗ[R] (Fin m → R))
    (F : (x : X) → V x ≃ₗ[R] (Fin n → R))
    (hEF : ∀ i j, Continuous (fun x =>
      linearCoordinateMatrix (F x) (E x) (LinearMap.id : V x →ₗ[R] V x) i j))
    (hFE : ∀ i j, Continuous (fun x =>
      linearCoordinateMatrix (E x) (F x) (LinearMap.id : V x →ₗ[R] V x) i j))
    (p : X × (Index m k → W)) :
    (dependentCoordinateTotalHomeomorph hadd hmul hWadd hsmul E F hEF hFE p).1 = p.1 := rfl

/-- Opposite frame changes are the actual inverse homeomorphisms. -/
theorem dependentCoordinateTotalHomeomorph_symm {m n k : Nat}
    (E : (x : X) → V x ≃ₗ[R] (Fin m → R))
    (F : (x : X) → V x ≃ₗ[R] (Fin n → R))
    (hEF : ∀ i j, Continuous (fun x =>
      linearCoordinateMatrix (F x) (E x) (LinearMap.id : V x →ₗ[R] V x) i j))
    (hFE : ∀ i j, Continuous (fun x =>
      linearCoordinateMatrix (E x) (F x) (LinearMap.id : V x →ₗ[R] V x) i j)) :
    (dependentCoordinateTotalHomeomorph (k := k) hadd hmul hWadd hsmul E F hEF hFE).symm =
      dependentCoordinateTotalHomeomorph hadd hmul hWadd hsmul F E hFE hEF := by
  apply Homeomorph.ext
  intro p
  rfl

/-- Reusing the same frame gives the identity total homeomorphism. -/
theorem dependentCoordinateTotalHomeomorph_refl {n k : Nat}
    (E : (x : X) → V x ≃ₗ[R] (Fin n → R))
    (hEE : ∀ i j, Continuous (fun x =>
      linearCoordinateMatrix (E x) (E x) (LinearMap.id : V x →ₗ[R] V x) i j)) :
    dependentCoordinateTotalHomeomorph (k := k) hadd hmul hWadd hsmul E E hEE hEE =
      Homeomorph.refl (X × (Index n k → W)) := by
  apply Homeomorph.ext
  intro p
  apply Prod.ext
  · rfl
  · change coordinateChange (E p.1) (E p.1) p.2 = p.2
    rw [coordinateChange_refl]
    rfl

/-- Dependent coordinate changes satisfy the exact cocycle as an equality of
native total-space homeomorphisms. -/
theorem dependentCoordinateTotalHomeomorph_trans {m n p k : Nat}
    (E : (x : X) → V x ≃ₗ[R] (Fin m → R))
    (F : (x : X) → V x ≃ₗ[R] (Fin n → R))
    (G : (x : X) → V x ≃ₗ[R] (Fin p → R))
    (hEF : ∀ i j, Continuous (fun x =>
      linearCoordinateMatrix (F x) (E x) (LinearMap.id : V x →ₗ[R] V x) i j))
    (hFE : ∀ i j, Continuous (fun x =>
      linearCoordinateMatrix (E x) (F x) (LinearMap.id : V x →ₗ[R] V x) i j))
    (hFG : ∀ i j, Continuous (fun x =>
      linearCoordinateMatrix (G x) (F x) (LinearMap.id : V x →ₗ[R] V x) i j))
    (hGF : ∀ i j, Continuous (fun x =>
      linearCoordinateMatrix (F x) (G x) (LinearMap.id : V x →ₗ[R] V x) i j))
    (hEG : ∀ i j, Continuous (fun x =>
      linearCoordinateMatrix (G x) (E x) (LinearMap.id : V x →ₗ[R] V x) i j))
    (hGE : ∀ i j, Continuous (fun x =>
      linearCoordinateMatrix (E x) (G x) (LinearMap.id : V x →ₗ[R] V x) i j)) :
    (dependentCoordinateTotalHomeomorph (k := k) hadd hmul hWadd hsmul E F hEF hFE).trans
      (dependentCoordinateTotalHomeomorph hadd hmul hWadd hsmul F G hFG hGF) =
        dependentCoordinateTotalHomeomorph hadd hmul hWadd hsmul E G hEG hGE := by
  apply Homeomorph.ext
  intro q
  apply Prod.ext
  · rfl
  · exact coordinateChange_trans_apply (E q.1) (F q.1) (G q.1) q.2

/-- Continuous local coefficients of a given dependent form section are
independent of the supplied frame when both transition matrices are continuous. -/
theorem continuous_dependentCoefficients_coordinate_iff {m n k : Nat}
    (E : (x : X) → V x ≃ₗ[R] (Fin m → R))
    (F : (x : X) → V x ≃ₗ[R] (Fin n → R))
    (hEF : ∀ i j, Continuous (fun x =>
      linearCoordinateMatrix (F x) (E x) (LinearMap.id : V x →ₗ[R] V x) i j))
    (hFE : ∀ i j, Continuous (fun x =>
      linearCoordinateMatrix (E x) (F x) (LinearMap.id : V x →ₗ[R] V x) i j))
    (a : (x : X) → (V x) [⋀^Fin k]→ₗ[R] W) :
    Continuous (fun x => coefficientsWithValues (E x) (a x)) ↔
      Continuous (fun x => coefficientsWithValues (F x) (a x)) := by
  constructor
  · intro h
    have ht := continuous_dependentCoordinateChange hadd hmul hWadd hsmul E F hEF
      (fun x => coefficientsWithValues (E x) (a x)) h
    simpa only [coordinateChange_coefficients] using ht
  · intro h
    have ht := continuous_dependentCoordinateChange hadd hmul hWadd hsmul F E hFE
      (fun x => coefficientsWithValues (F x) (a x)) h
    simpa only [coordinateChange_coefficients] using ht

end Lee.ChoiceFree.ExteriorBasis
end -- Close the original anonymous public section.
end LeeChoiceFreePart104

/-! Part 105: Lee.LinearAlgebra.ChoiceFreeVectorBundleTopology
Source SHA256: a434c2b9b90d54d31f6d7802dfd895db8060cdc08ec1361cd4ea8fe3a81bfd5f
-/
section LeeChoiceFreePart105





/-!
# Actual vector-bundle topologies from supplied local linear coordinates

The fibers form an actual dependent family. Local linear equivalences are data;
coverage is only a proposition. Continuous scalar entries of the relative frame
matrices imply continuous joint coordinate changes and hence actual local
homeomorphisms for the constructed total topology. No chart is selected for a
base point, and no smoothness or concrete real-number interface is assumed.
-/

@[expose] public section
set_option autoImplicit false

namespace Lee.ChoiceFree.BundleCoordinates

open Set
open Lee.Topology.ChoiceFree
open Lee.ChoiceFree.Exterior Lee.ChoiceFree.ExteriorBasis

universe uR uB uV uI

/-- Supplied local linear coordinates on an actual dependent family of fibers. -/
structure LinearChartData (R : Type uR) (B : Type uB) (V : B → Type uV)
    [Field R] [∀ x, AddCommGroup (V x)] [∀ x, Module R (V x)]
    (ι : Type uI) (n : ι → Nat) where
  baseSet : ι → Set B
  coordinate : ∀ i (x : baseSet i), V x.val ≃ₗ[R] (Fin (n i) → R)

section DependentLinearContinuity

variable {X R : Type*} {V : X → Type*} [Field R]
  [∀ x, AddCommGroup (V x)] [∀ x, Module R (V x)]
  [tX : TopologicalSpace X] [tR : TopologicalSpace R]

local instance instVectorBundleFiniteProduct {m : Nat} :
    TopologicalSpace (Fin m → R) := piTopology (fun _ => tR)

local instance instVectorBundleParameterProduct {m : Nat} :
    TopologicalSpace (X × (Fin m → R)) :=
  productTopology tX (piTopology (fun _ => tR))

/-- Joint continuity of relative linear coordinates when the vector carrier
itself depends on the parameter. Only the actual scalar matrix entries enter. -/
theorem continuous_dependentLinearCoordinates
    (hadd : JointNeighborhoodContinuous (fun a b : R => a + b))
    (hmul : JointNeighborhoodContinuous (fun a b : R => a * b))
    {m n : Nat} (E : ∀ x, V x ≃ₗ[R] (Fin m → R))
    (F : ∀ x, V x ≃ₗ[R] (Fin n → R))
    (hA : ∀ i j, Continuous (fun x =>
      linearCoordinateMatrix (E x) (F x) (LinearMap.id : V x →ₗ[R] V x) i j)) :
    @Continuous (X × (Fin m → R)) (Fin n → R)
      (productTopology tX (piTopology (fun _ => tR)))
      (piTopology (fun _ => tR))
      (fun p => F p.1 ((E p.1).symm p.2)) := by
  apply (pi_continuous_iff _).2
  intro i
  have h : Continuous (fun p : X × (Fin m → R) =>
      ((List.finRange m).map fun j =>
        linearCoordinateMatrix (E p.1) (F p.1)
          (LinearMap.id : V p.1 →ₗ[R] V p.1) i j * p.2 j).sum) := by
    apply continuous_list_sum hadd
    intro j _
    exact continuous_binary_of_jointNeighborhoodContinuous hmul _ _
      ((hA i j).comp continuous_product_fst)
      ((continuous_pi_eval j).comp continuous_product_snd)
  have heq : (fun p : X × (Fin m → R) =>
      ((List.finRange m).map fun j =>
        linearCoordinateMatrix (E p.1) (F p.1)
          (LinearMap.id : V p.1 →ₗ[R] V p.1) i j * p.2 j).sum) =
      (fun p => F p.1 ((E p.1).symm p.2) i) := by
    funext p
    exact congrFun (matrixLinear_linearCoordinateMatrix
      (E p.1) (F p.1) (LinearMap.id : V p.1 →ₗ[R] V p.1) p.2) i
  rw [heq] at h
  exact h

end DependentLinearContinuity

variable {R : Type uR} {B : Type uB} {V : B → Type uV}
  [Field R] [∀ x, AddCommGroup (V x)] [∀ x, Module R (V x)]
  {ι : Type uI} {n : ι → Nat} (A : LinearChartData R B V ι n)

namespace LinearChartData

/-- The supplied linear charts, viewed as actual fiber equivalences. -/
def vectorAtlas : FiberAtlas.ChartData ι B V (fun i => Fin (n i) → R) where
  baseSet := A.baseSet
  coordinate i x := (A.coordinate i x).toEquiv

/-- Relative coordinate matrix taking chart i coordinates to chart j coordinates. -/
def transitionMatrix (i j : ι) (x : (A.baseSet i ∩ A.baseSet j : Set B)) :
    Fin (n j) → Fin (n i) → R :=
  linearCoordinateMatrix (A.coordinate i ⟨x.val, x.property.1⟩)
    (A.coordinate j ⟨x.val, x.property.2⟩)
    (LinearMap.id : V x.val →ₗ[R] V x.val)

/-- Exact entry-continuity hypothesis on every actual overlap. -/
def MatrixContinuous (tB : TopologicalSpace B) (tR : TopologicalSpace R) : Prop :=
  ∀ i j r s, @Continuous ((A.baseSet i ∩ A.baseSet j : Set B)) R
    (@subspaceTopology B tB ((A.baseSet i ∩ A.baseSet j : Set B))) tR
    (fun x => A.transitionMatrix i j x r s)

/-- The actual total-space topology, defined without choosing any local frame. -/
@[instance_reducible]
def vectorTotalTopology (tB : TopologicalSpace B) (tR : TopologicalSpace R) :
    TopologicalSpace (Sigma V) :=
  A.vectorAtlas.totalTopology tB (fun i => piTopology (fun _ : Fin (n i) => tR))

/-- Swapping the order of the two open sets is an explicit continuous map. -/
theorem continuous_overlapSwap (tB : TopologicalSpace B) (i j : ι) :
    @Continuous ((A.baseSet i ∩ A.baseSet j : Set B)) ((A.baseSet j ∩ A.baseSet i : Set B))
      (@subspaceTopology B tB ((A.baseSet i ∩ A.baseSet j : Set B)))
      (@subspaceTopology B tB ((A.baseSet j ∩ A.baseSet i : Set B)))
      (fun x => ⟨x.val, x.property.2, x.property.1⟩) := by
  apply (continuous_to_induced_iff Subtype.val
    (fun x : (A.baseSet i ∩ A.baseSet j : Set B) =>
      (⟨x.val, x.property.2, x.property.1⟩ : (A.baseSet j ∩ A.baseSet i : Set B)))
    tB (@subspaceTopology B tB ((A.baseSet i ∩ A.baseSet j : Set B)))).2
  exact continuous_induced Subtype.val tB

/-- The entries for the reverse coordinate direction are continuous on the
same overlap; this transports a given hypothesis, without computing an inverse. -/
theorem continuous_reverseTransitionMatrix (tB : TopologicalSpace B)
    (tR : TopologicalSpace R) (hA : A.MatrixContinuous tB tR)
    (i j : ι) (r : Fin (n i)) (s : Fin (n j)) :
    @Continuous ((A.baseSet i ∩ A.baseSet j : Set B)) R
      (@subspaceTopology B tB ((A.baseSet i ∩ A.baseSet j : Set B))) tR
      (fun x => linearCoordinateMatrix
        (A.coordinate j ⟨x.val, x.property.2⟩)
        (A.coordinate i ⟨x.val, x.property.1⟩)
        (LinearMap.id : V x.val →ₗ[R] V x.val) r s) :=
  (hA j i r s).comp (A.continuous_overlapSwap tB i j)

variable [tB : TopologicalSpace B] [tR : TopologicalSpace R]

/-- Primitive field-operation continuity and relative matrix entries imply
the actual fiber-atlas transition compatibility. No desired chart continuity
is assumed as a premise. -/
theorem vectorAtlas_compatible
    (hadd : JointNeighborhoodContinuous (fun a b : R => a + b))
    (hmul : JointNeighborhoodContinuous (fun a b : R => a * b))
    (hopen : ∀ i, IsOpen (A.baseSet i)) (hA : A.MatrixContinuous tB tR) :
    FiberAtlas.Compatible A.vectorAtlas tB
      (fun i => piTopology (fun _ : Fin (n i) => tR)) := by
  constructor
  · exact hopen
  · intro i j
    let : TopologicalSpace ((A.baseSet i ∩ A.baseSet j : Set B)) :=
      subspaceTopology ((A.baseSet i ∩ A.baseSet j : Set B))
    exact continuous_dependentLinearCoordinates hadd hmul
      (fun x : (A.baseSet i ∩ A.baseSet j : Set B) =>
        A.coordinate i ⟨x.val, x.property.1⟩)
      (fun x : (A.baseSet i ∩ A.baseSet j : Set B) =>
        A.coordinate j ⟨x.val, x.property.2⟩)
      (hA i j)

/-- The supplied linear trivialization is an actual homeomorphism over its
open base set for the newly constructed total topology. -/
def vectorChartHomeomorph
    (hadd : JointNeighborhoodContinuous (fun a b : R => a + b))
    (hmul : JointNeighborhoodContinuous (fun a b : R => a * b))
    (hopen : ∀ i, IsOpen (A.baseSet i)) (hA : A.MatrixContinuous tB tR)
    (i : ι) :
    @Homeomorph (A.vectorAtlas.source i) (A.baseSet i × (Fin (n i) → R))
      (@subspaceTopology (Sigma V) (A.vectorTotalTopology tB tR)
        (A.vectorAtlas.source i))
      (A.vectorAtlas.modelTopology tB
        (fun j => piTopology (fun _ : Fin (n j) => tR)) i) :=
  A.vectorAtlas.chartHomeomorph tB
    (fun j => piTopology (fun _ : Fin (n j) => tR))
    (A.vectorAtlas_compatible hadd hmul hopen hA) i

@[simp] theorem vectorChartHomeomorph_apply
    (hadd : JointNeighborhoodContinuous (fun a b : R => a + b))
    (hmul : JointNeighborhoodContinuous (fun a b : R => a * b))
    (hopen : ∀ i, IsOpen (A.baseSet i)) (hA : A.MatrixContinuous tB tR)
    (i : ι) (p : A.vectorAtlas.source i) :
    (@Homeomorph.toEquiv (A.vectorAtlas.source i)
      (A.baseSet i × (Fin (n i) → R))
      (@subspaceTopology (Sigma V) (A.vectorTotalTopology tB tR)
        (A.vectorAtlas.source i))
      (A.vectorAtlas.modelTopology tB
        (fun j => piTopology (fun _ : Fin (n j) => tR)) i)
      (A.vectorChartHomeomorph hadd hmul hopen hA i)) p =
      (⟨p.val.1, p.property⟩, A.coordinate i ⟨p.val.1, p.property⟩ p.val.2) := rfl

/-- The total vector projection is continuous for the explicit topology. -/
theorem continuous_vectorProjection :
    @Continuous (Sigma V) B (A.vectorTotalTopology tB tR) tB Sigma.fst :=
  A.vectorAtlas.continuous_projection tB
    (fun i => piTopology (fun _ : Fin (n i) => tR))

/-- For an open base cover the projection is an actual open quotient map.
Each model has the explicit zero vector; no point is chosen from nonemptiness. -/
theorem isOpenQuotientMap_vectorProjection
    (hopen : ∀ i, IsOpen (A.baseSet i))
    (hcover : ∀ x, ∃ i, x ∈ A.baseSet i) :
    @IsOpenQuotientMap (Sigma V) B (A.vectorTotalTopology tB tR) tB Sigma.fst :=
  A.vectorAtlas.isOpenQuotientMap_projection tB
    (fun i => piTopology (fun _ : Fin (n i) => tR)) hopen hcover
    (fun _ => ⟨fun _ => 0⟩)

omit tB tR in
/-- A base cover supplies mere finite-coordinate existence in each fiber.
Only a proposition is concluded, so this does not select a frame function. -/
theorem hasFiniteCoordinates_at (hcover : ∀ x, ∃ i, x ∈ A.baseSet i) (x : B) :
    FiniteCoordinates.HasFiniteCoordinates R (V x) := by
  obtain ⟨i, hi⟩ := hcover x
  exact ⟨n i, ⟨A.coordinate i ⟨x, hi⟩⟩⟩

/-- The topology induced on an actual vector fiber is its supplied coordinate
topology, as a literal equality of native topological structures. -/
theorem vectorFiberTopology_eq_coordinate
    (hadd : JointNeighborhoodContinuous (fun a b : R => a + b))
    (hmul : JointNeighborhoodContinuous (fun a b : R => a * b))
    (hopen : ∀ i, IsOpen (A.baseSet i)) (hA : A.MatrixContinuous tB tR)
    (i : ι) (x : A.baseSet i) :
    A.vectorAtlas.fiberTopology tB
      (fun j => piTopology (fun _ : Fin (n j) => tR)) x.val =
      FiniteCoordinates.finiteCoordinateTopology (A.coordinate i x) tR :=
  A.vectorAtlas.fiberTopology_eq_induced_coordinate tB
    (fun j => piTopology (fun _ : Fin (n j) => tR))
    (A.vectorAtlas_compatible hadd hmul hopen hA) i x

/-- Every fiber of the constructed total space has exactly its previously
constructed intrinsic topology; the local chart exists only inside this proof. -/
theorem vectorFiberTopology_eq_intrinsic
    (hadd : JointNeighborhoodContinuous (fun a b : R => a + b))
    (hmul : JointNeighborhoodContinuous (fun a b : R => a * b))
    (hopen : ∀ i, IsOpen (A.baseSet i)) (hA : A.MatrixContinuous tB tR)
    (hcover : ∀ x, ∃ i, x ∈ A.baseSet i) (x : B) :
    A.vectorAtlas.fiberTopology tB
      (fun j => piTopology (fun _ : Fin (n j) => tR)) x =
      FiniteCoordinates.intrinsicCoordinateTopology tR hadd
        (FiniteCoordinates.finiteCoordinate_continuous_scalarMultiplier hmul)
        (A.hasFiniteCoordinates_at hcover x) := by
  obtain ⟨i, hi⟩ := hcover x
  rw [A.vectorFiberTopology_eq_coordinate hadd hmul hopen hA i ⟨x, hi⟩]
  exact (FiniteCoordinates.intrinsicCoordinateTopology_eq tR hadd
    (FiniteCoordinates.finiteCoordinate_continuous_scalarMultiplier hmul)
    (A.hasFiniteCoordinates_at hcover x) (A.coordinate i ⟨x, hi⟩)).symm

/-- A supplied vector section is continuous exactly when all of its actual
local scalar coordinate functions are continuous. -/
theorem continuous_vectorSection_iff
    (hadd : JointNeighborhoodContinuous (fun a b : R => a + b))
    (hmul : JointNeighborhoodContinuous (fun a b : R => a * b))
    (hopen : ∀ i, IsOpen (A.baseSet i)) (hA : A.MatrixContinuous tB tR)
    (hcover : ∀ x, ∃ i, x ∈ A.baseSet i) (s : ∀ x, V x) :
    @Continuous B (Sigma V) tB (A.vectorTotalTopology tB tR)
      (fun x => ⟨x, s x⟩) ↔
      ∀ i r, @Continuous (A.baseSet i) R
        (@subspaceTopology B tB (A.baseSet i)) tR
        (fun x => A.coordinate i x (s x.val) r) := by
  have h := A.vectorAtlas.continuous_section_iff tB
    (fun j => piTopology (fun _ : Fin (n j) => tR))
    (A.vectorAtlas_compatible hadd hmul hopen hA) hcover s
  constructor
  · intro hs i
    exact (@pi_continuous_iff (Fin (n i)) (fun _ => R) (A.baseSet i)
      (fun _ => tR) (@subspaceTopology B tB (A.baseSet i))
      (fun x => A.coordinate i x (s x.val))).1 ((h.1 hs) i)
  · intro hs
    apply h.2
    intro i
    exact (@pi_continuous_iff (Fin (n i)) (fun _ => R) (A.baseSet i)
      (fun _ => tR) (@subspaceTopology B tB (A.baseSet i))
      (fun x => A.coordinate i x (s x.val))).2 (hs i)

/-- The actual zero section is continuous; its values are supplied canonically
by the module structures, with no selection from nonempty fibers. -/
theorem continuous_vectorZeroSection
    (hadd : JointNeighborhoodContinuous (fun a b : R => a + b))
    (hmul : JointNeighborhoodContinuous (fun a b : R => a * b))
    (hopen : ∀ i, IsOpen (A.baseSet i)) (hA : A.MatrixContinuous tB tR)
    (hcover : ∀ x, ∃ i, x ∈ A.baseSet i) :
    @Continuous B (Sigma V) tB (A.vectorTotalTopology tB tR)
      (fun x => ⟨x, 0⟩) := by
  apply (A.continuous_vectorSection_iff hadd hmul hopen hA hcover (fun _ => 0)).2
  intro i r
  have heq : (fun x : A.baseSet i => A.coordinate i x (0 : V x.val) r) =
      (fun _ : A.baseSet i => (0 : R)) := by
    funext x
    exact congrFun (A.coordinate i x).map_zero r
  rw [heq]
  exact @continuous_constant (A.baseSet i) R
    (@subspaceTopology B tB (A.baseSet i)) tR 0

end LinearChartData

end Lee.ChoiceFree.BundleCoordinates
end -- Close the original anonymous public section.
end LeeChoiceFreePart105

/-! Part 106: Lee.LinearAlgebra.ChoiceFreeExteriorBundleTopology
Source SHA256: 3ef765a37b88d4b4d73a5d91a8084c94171fdaad54299eb7779c57dd458ae8bf
-/
section LeeChoiceFreePart106






/-!
# Actual exterior total spaces and continuous sections without chart selection

Supplied local linear frames on a dependent vector family induce actual local
coefficient equivalences on its native alternating-map fibers. Primitive scalar
and value continuity, together with the actual relative frame-matrix entries,
prove their transition compatibility. The total topology, local homeomorphisms,
open quotient projection, canonical induced fiber topology and coefficient
criterion for continuous sections are then genuine constructed objects/results.
No compactness, selected chart, smooth atlas or real-number specialization is used.
-/

@[expose] public section
set_option autoImplicit false

namespace Lee.ChoiceFree.BundleCoordinates

open Set
open Lee.Topology.ChoiceFree
open Lee.ChoiceFree.Exterior Lee.ChoiceFree.ExteriorBasis
open Lee.ChoiceFree.IncreasingIndices

universe uR uB uV uI uW

variable {R : Type uR} {B : Type uB} {V : B → Type uV}
  [Field R] [CharZero R] [∀ x, AddCommGroup (V x)] [∀ x, Module R (V x)]
  {ι : Type uI} {n : ι → Nat} (A : LinearChartData R B V ι n)
  (W : Type uW) [AddCommGroup W] [Module R W]

namespace LinearChartData

/-- The actual exterior fiber atlas induced by the supplied local linear frames. -/
def exteriorAtlas (k : Nat) :
    FiberAtlas.ChartData ι B (fun x => V x [⋀^Fin k]→ₗ[R] W)
      (fun i => Index (n i) k → W) where
  baseSet := A.baseSet
  coordinate i x := (coordinatesWithValuesEquiv (W := W) (k := k)
    (A.coordinate i x)).toEquiv

/-- The actual exterior total topology on the dependent sum of native forms. -/
@[instance_reducible]
def exteriorTotalTopology (k : Nat) (tB : TopologicalSpace B)
    (tW : TopologicalSpace W) :
    TopologicalSpace (Sigma (fun x => V x [⋀^Fin k]→ₗ[R] W)) :=
  (A.exteriorAtlas W k).totalTopology tB (fun i => coefficientTopology (n i) k tW)

/-- The actual fiber transition is exactly the earlier coefficient coordinate change. -/
theorem exteriorAtlas_transition (k : Nat) (i j : ι)
    (p : ((A.baseSet i ∩ A.baseSet j : Set B)) × (Index (n i) k → W)) :
    (A.exteriorAtlas W k).fiberTransition i j p =
      coordinateChange (A.coordinate i ⟨p.1.val, p.1.property.1⟩)
        (A.coordinate j ⟨p.1.val, p.1.property.2⟩) p.2 := rfl

variable [tB : TopologicalSpace B] [tR : TopologicalSpace R] [tW : TopologicalSpace W]

variable (hadd : JointNeighborhoodContinuous (fun a b : R => a + b))
  (hmul : JointNeighborhoodContinuous (fun a b : R => a * b))
  (hWadd : JointNeighborhoodContinuous (fun a b : W => a + b))
  (hsmul : JointNeighborhoodContinuous (fun a : R => fun w : W => a • w))
  (hopen : ∀ i, IsOpen (A.baseSet i)) (hA : A.MatrixContinuous tB tR)

include hadd hmul hWadd hsmul hopen hA

/-- Continuity of actual scalar frame entries gives exterior atlas
compatibility on dependent fibers. The target transition continuity is proved. -/
theorem exteriorAtlas_compatible (k : Nat) :
    FiberAtlas.Compatible (A.exteriorAtlas W k) tB
      (fun i => coefficientTopology (n i) k tW) := by
  constructor
  · exact hopen
  · intro i j
    let : TopologicalSpace ((A.baseSet i ∩ A.baseSet j : Set B)) :=
      subspaceTopology ((A.baseSet i ∩ A.baseSet j : Set B))
    exact continuous_dependentCoordinateChange_joint hadd hmul hWadd hsmul
      (fun x : (A.baseSet i ∩ A.baseSet j : Set B) =>
        A.coordinate i ⟨x.val, x.property.1⟩)
      (fun x : (A.baseSet i ∩ A.baseSet j : Set B) =>
        A.coordinate j ⟨x.val, x.property.2⟩)
      (A.continuous_reverseTransitionMatrix tB tR hA i j)

/-- The actual increasing-coefficient local trivialization is a native
homeomorphism for the constructed exterior total topology. -/
def exteriorChartHomeomorph (k : Nat) (i : ι) :
    @Homeomorph ((A.exteriorAtlas W k).source i)
      (A.baseSet i × (Index (n i) k → W))
      (@subspaceTopology (Sigma (fun x => V x [⋀^Fin k]→ₗ[R] W))
        (A.exteriorTotalTopology W k tB tW) ((A.exteriorAtlas W k).source i))
      ((A.exteriorAtlas W k).modelTopology tB
        (fun j => coefficientTopology (n j) k tW) i) :=
  (A.exteriorAtlas W k).chartHomeomorph tB
    (fun j => coefficientTopology (n j) k tW)
    (A.exteriorAtlas_compatible W hadd hmul hWadd hsmul hopen hA k) i

@[simp] theorem exteriorChartHomeomorph_apply (k : Nat) (i : ι)
    (p : (A.exteriorAtlas W k).source i) :
    (@Homeomorph.toEquiv ((A.exteriorAtlas W k).source i)
      (A.baseSet i × (Index (n i) k → W))
      (@subspaceTopology (Sigma (fun x => V x [⋀^Fin k]→ₗ[R] W))
        (A.exteriorTotalTopology W k tB tW) ((A.exteriorAtlas W k).source i))
      ((A.exteriorAtlas W k).modelTopology tB
        (fun j => coefficientTopology (n j) k tW) i)
      (A.exteriorChartHomeomorph W hadd hmul hWadd hsmul hopen hA k i)) p =
      (⟨p.val.1, p.property⟩,
        coefficientsWithValues (A.coordinate i ⟨p.val.1, p.property⟩) p.val.2) := rfl

@[simp] theorem exteriorChartHomeomorph_symm_apply_val (k : Nat) (i : ι)
    (p : A.baseSet i × (Index (n i) k → W)) :
    ((@Homeomorph.toEquiv ((A.exteriorAtlas W k).source i)
      (A.baseSet i × (Index (n i) k → W))
      (@subspaceTopology (Sigma (fun x => V x [⋀^Fin k]→ₗ[R] W))
        (A.exteriorTotalTopology W k tB tW) ((A.exteriorAtlas W k).source i))
      ((A.exteriorAtlas W k).modelTopology tB
        (fun j => coefficientTopology (n j) k tW) i)
      (A.exteriorChartHomeomorph W hadd hmul hWadd hsmul hopen hA k i)).symm p).val =
      ⟨p.1.val, synthesizeWithValues (A.coordinate i p.1) p.2⟩ := rfl

/-- The source of every exterior coefficient chart is open. -/
theorem isOpen_exteriorChartSource (k : Nat) (i : ι) :
    @IsOpen (Sigma (fun x => V x [⋀^Fin k]→ₗ[R] W))
      (A.exteriorTotalTopology W k tB tW) ((A.exteriorAtlas W k).source i) :=
  (A.exteriorAtlas W k).isOpen_source tB
    (fun j => coefficientTopology (n j) k tW)
    (A.exteriorAtlas_compatible W hadd hmul hWadd hsmul hopen hA k) i

omit tR hadd hmul hWadd hsmul hopen hA in
/-- The actual exterior total projection is continuous. -/
theorem continuous_exteriorProjection (k : Nat) :
    @Continuous (Sigma (fun x => V x [⋀^Fin k]→ₗ[R] W)) B
      (A.exteriorTotalTopology W k tB tW) tB Sigma.fst :=
  (A.exteriorAtlas W k).continuous_projection tB
    (fun i => coefficientTopology (n i) k tW)

omit tR hadd hmul hWadd hsmul hA in
/-- With an open cover the exterior projection is an actual open quotient map.
The coefficient models have their explicitly given zero functions. -/
theorem isOpenQuotientMap_exteriorProjection
    (hcover : ∀ x, ∃ i, x ∈ A.baseSet i) (k : Nat) :
    @IsOpenQuotientMap (Sigma (fun x => V x [⋀^Fin k]→ₗ[R] W)) B
      (A.exteriorTotalTopology W k tB tW) tB Sigma.fst :=
  (A.exteriorAtlas W k).isOpenQuotientMap_projection tB
    (fun i => coefficientTopology (n i) k tW) hopen hcover
    (fun _ => ⟨fun _ => 0⟩)

/-- The topology induced on a fiber by the total space is precisely its
actual increasing-coordinate topology in every chart containing the point. -/
theorem exteriorFiberTopology_eq_coordinate (k : Nat) (i : ι) (x : A.baseSet i) :
    (A.exteriorAtlas W k).fiberTopology tB
      (fun j => coefficientTopology (n j) k tW) x.val =
      alternatingCoordinateTopology (k := k) (A.coordinate i x) tW :=
  (A.exteriorAtlas W k).fiberTopology_eq_induced_coordinate tB
    (fun j => coefficientTopology (n j) k tW)
    (A.exteriorAtlas_compatible W hadd hmul hWadd hsmul hopen hA k) i x

/-- Each actual induced exterior fiber has its canonical pointwise topology.
A cover witness is used only locally in this proposition-valued proof. -/
theorem exteriorFiberTopology_eq_pointwise
    (hcover : ∀ x, ∃ i, x ∈ A.baseSet i) (k : Nat) (x : B) :
    (A.exteriorAtlas W k).fiberTopology tB
      (fun j => coefficientTopology (n j) k tW) x =
      alternatingPointwiseTopology (R := R) (V := V x) (k := k) tW := by
  obtain ⟨i, hi⟩ := hcover x
  rw [A.exteriorFiberTopology_eq_coordinate W hadd hmul hWadd hsmul hopen hA k i ⟨x, hi⟩]
  apply alternatingCoordinateTopology_eq_pointwise hWadd
  intro r
  exact continuous_binary_of_jointNeighborhoodContinuous hsmul
    (fun _ : W => r) id (continuous_constant r)
    (@Continuous.mk W W tW tW id (fun _ hU => hU))

/-- Continuity of a supplied exterior section is exactly continuity of every
local increasing coefficient, with no topology assumed on the varying vector carriers. -/
theorem continuous_exteriorSection_iff
    (hcover : ∀ x, ∃ i, x ∈ A.baseSet i) (k : Nat)
    (s : ∀ x, V x [⋀^Fin k]→ₗ[R] W) :
    @Continuous B (Sigma (fun x => V x [⋀^Fin k]→ₗ[R] W)) tB
      (A.exteriorTotalTopology W k tB tW) (fun x => ⟨x, s x⟩) ↔
      ∀ i I, @Continuous (A.baseSet i) W
        (@subspaceTopology B tB (A.baseSet i)) tW
        (fun x => coefficientsWithValues (A.coordinate i x) (s x.val) I) := by
  have h := (A.exteriorAtlas W k).continuous_section_iff tB
    (fun j => coefficientTopology (n j) k tW)
    (A.exteriorAtlas_compatible W hadd hmul hWadd hsmul hopen hA k) hcover s
  constructor
  · intro hs i
    exact (@pi_continuous_iff (Index (n i) k) (fun _ => W) (A.baseSet i)
      (fun _ => tW) (@subspaceTopology B tB (A.baseSet i))
      (fun x => coefficientsWithValues (A.coordinate i x) (s x.val))).1 ((h.1 hs) i)
  · intro hs
    apply h.2
    intro i
    exact (@pi_continuous_iff (Index (n i) k) (fun _ => W) (A.baseSet i)
      (fun _ => tW) (@subspaceTopology B tB (A.baseSet i))
      (fun x => coefficientsWithValues (A.coordinate i x) (s x.val))).2 (hs i)

/-- The actual zero exterior section is continuous in every natural degree. -/
theorem continuous_exteriorZeroSection
    (hcover : ∀ x, ∃ i, x ∈ A.baseSet i) (k : Nat) :
    @Continuous B (Sigma (fun x => V x [⋀^Fin k]→ₗ[R] W)) tB
      (A.exteriorTotalTopology W k tB tW) (fun x => ⟨x, 0⟩) := by
  apply (A.continuous_exteriorSection_iff W hadd hmul hWadd hsmul hopen hA hcover k
    (fun _ => 0)).2
  intro i I
  have heq : (fun x : A.baseSet i =>
      coefficientsWithValues (A.coordinate i x) (0 : V x.val [⋀^Fin k]→ₗ[R] W) I) =
      (fun _ : A.baseSet i => (0 : W)) := by
    funext x
    exact congrFun (coefficientsWithValues (W := W) (k := k) (A.coordinate i x)).map_zero I
  rw [heq]
  exact @continuous_constant (A.baseSet i) W
    (@subspaceTopology B tB (A.baseSet i)) tW 0

/-- Addition of actual continuous exterior sections is continuous. -/
theorem continuous_exteriorSection_add
    (hcover : ∀ x, ∃ i, x ∈ A.baseSet i) (k : Nat)
    (s t : ∀ x, V x [⋀^Fin k]→ₗ[R] W)
    (hs : @Continuous B (Sigma (fun x => V x [⋀^Fin k]→ₗ[R] W)) tB
      (A.exteriorTotalTopology W k tB tW) (fun x => ⟨x, s x⟩))
    (ht : @Continuous B (Sigma (fun x => V x [⋀^Fin k]→ₗ[R] W)) tB
      (A.exteriorTotalTopology W k tB tW) (fun x => ⟨x, t x⟩)) :
    @Continuous B (Sigma (fun x => V x [⋀^Fin k]→ₗ[R] W)) tB
      (A.exteriorTotalTopology W k tB tW) (fun x => ⟨x, s x + t x⟩) := by
  apply (A.continuous_exteriorSection_iff W hadd hmul hWadd hsmul hopen hA hcover k _).2
  intro i I
  let : TopologicalSpace (A.baseSet i) := subspaceTopology (A.baseSet i)
  have hs' := (A.continuous_exteriorSection_iff W hadd hmul hWadd hsmul hopen hA hcover k s).1 hs i I
  have ht' := (A.continuous_exteriorSection_iff W hadd hmul hWadd hsmul hopen hA hcover k t).1 ht i I
  have heq : (fun x : A.baseSet i =>
      coefficientsWithValues (A.coordinate i x) (s x.val + t x.val) I) =
      (fun x => coefficientsWithValues (A.coordinate i x) (s x.val) I +
        coefficientsWithValues (A.coordinate i x) (t x.val) I) := by
    funext x
    exact congrFun ((coefficientsWithValues (A.coordinate i x)).map_add (s x.val) (t x.val)) I
  rw [heq]
  exact continuous_binary_of_jointNeighborhoodContinuous hWadd _ _ hs' ht'

end LinearChartData

end Lee.ChoiceFree.BundleCoordinates
end -- Close the original anonymous public section.
end LeeChoiceFreePart106
