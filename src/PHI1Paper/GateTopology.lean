module
public import PHI1Paper.OpenCalculus
public import PHI1Paper.OpenLength
public import PHI1Paper.RawReflection
@[expose] public section

namespace PhiMeans.ChoiceFree.PHI1.Hausdorff
open Set BracketedReal ExtendedCutIntegral
open PHI1ACFree.CompactAnalysis
set_option autoImplicit false
universe u
local notation "C" => CutReal
local notation "Q" => ConstructiveRational

private local instance (priority := 2500) : IsOrderedRing Q :=
  BracketedReal.orderedRingOfStrictLinearOrder
private local instance (priority := 2500) : NoMaxOrder Q :=
  ⟨fun a => ⟨a+1,lt_add_of_pos_right a ConstructiveRational.zero_lt_fraction_one⟩⟩
private local instance (priority := 2500) : AddLeftReflectLE Q where
  le_of_add_le_add_left h := IsOrderedCancelAddMonoid.le_of_add_le_add_left _ _ _ h
private local instance (priority := 2500) : AddRightReflectLE Q where
  le_of_add_le_add_right h := IsOrderedCancelAddMonoid.le_of_add_le_add_right _ _ _ h
private local instance : IsOrderedRing C := FiniteMeasurablePartition.cutOrderedRing
private local instance (priority := 2500) : AddLeftReflectLE C where
  le_of_add_le_add_left {a _ _} h := by
    have H := BracketedReal.add_le_add (le_rfl : -a ≤ -a) h
    simpa only [← _root_.add_assoc, neg_add_cancel, _root_.zero_add] using H
private local instance (priority := 2500) : AddRightReflectLE C where
  le_of_add_le_add_right {a _ _} h := by
    have H := BracketedReal.add_le_add h (le_rfl : -a ≤ -a)
    simpa only [_root_.add_assoc, add_neg_cancel, _root_.add_zero] using H
open PHI1ACFree PHI1Paper.Specialize
set_option maxHeartbeats 1300000
variable (em : ∀ P : Prop, P ∨ ¬P)
variable {X : Type} {d : DistanceData C X} {a b x y z w : X}




namespace AtlasConstruction
open CoordinateAtlas Energy CutEuclidean Track LocalFlow LengthConverse
set_option maxHeartbeats 4900000
set_option maxRecDepth 8200
variable {n : ℕ} {p q : X} {r s t u h l k δ σ τ ε : C}
local notation "E" => Tangent n

variable {F B : LocalChart X n} {O : Set X → Prop}
  {S : X → X} {x₀ y₀ : Tangent n} {T U : Tangent n ≃ₗ[C] Tangent n} {R r₁ : C}

variable {J : Set (LocalChart X n)} {v z : Tangent n}

variable {u₀ v₀ : C → Tangent n} {G : Tangent n → Tangent n → Tangent n → C}
  {N : Tangent n → Tangent n → C} {γ : C → X}

open Lee.Topology.ChoiceFree Rinow CountableCharts
variable [tX : TopologicalSpace X]

theorem open_iff (W : Set X) : Generated IsOpen W ↔ IsOpen W := by
  refine ⟨?_,fun h _ i => ⟨W,h,i,fun _ k => k⟩⟩
  intro h
  let B : Set (Set X) := {V | IsOpen V ∧ V ⊆ W}
  have e : W=⋃₀ B := by
    apply Set.ext
    intro x
    constructor
    · intro i
      obtain ⟨V,o,k,l⟩ := h x i
      exact ⟨V,⟨o,l⟩,k⟩
    rintro ⟨V,j,k⟩
    exact j.2 k
  rw [e]
  exact tX.isOpen_sUnion B fun _ j => j.1

theorem numbered [SecondCountableTopology X] :
    ∃ U : ℕ → Set X, Numbered IsOpen U := by
  obtain ⟨B⟩ := nonempty_enumeratedBasis_of_secondCountable (X := X)
  exact ⟨B.sets,fun i => (open_iff _).mpr (B.isOpen i),B.exists_subset⟩

/-- Connected Hausdorff space with a compatible atlas on arbitrary
open subsets of finite-dimensional space. The tensor data are pointwise.
There are no predicates on path distances or geodesics in this record. -/
structure Riemannian (J : Set (LocalChart X n)) : Prop where
  separated : ∀ x y : X, x≠y → ∃ U V : Set X, IsOpen U ∧ IsOpen V ∧ x∈U ∧ y∈V ∧ ∀ z, z∈U → z∈V → False
  connected : ∀ W : Set X, IsOpen W → IsOpen Wᶜ → ∀ x∈W, ∀ y, y∈W
  covers : ∀ p, ∃ F∈J, ∃ x∈F.region, F.put x=p
  patch : ∀ F∈J, OpenChart F IsOpen
  tensor : ∀ F∈J, ∃ D H, TwiceDifferentiable F D H
  overlaps : ∀ F∈J, ∀ B∈J, Preserves id F B

include em in
theorem Riemannian.atlas (a : Riemannian J) : Atlas J IsOpen := by
  refine ⟨a.separated,a.covers,a.patch,?_,a.overlaps⟩
  intro F j
  obtain ⟨D,H,w⟩ := a.tensor _ j
  exact ⟨D,H,w.regular em⟩

theorem Riemannian.connect (a : Riemannian J) : Energy.Connected (@IsOpen X tX) :=
  fun W i j => a.connected W ((open_iff W).mp i) ((open_iff Wᶜ).mp j)

def Riemannian.metric (a : Riemannian J) (spec : HasDescriptions X) : DistanceData C X :=
  (a.atlas em).distance em spec a.connect

theorem Riemannian.metric_spec (a : Riemannian J) (spec : HasDescriptions X) :
    ByArcs (a.metric em spec) J ∧
    (∀ W, IsCutOpenIn (a.metric em spec) univ W ↔ IsOpen W) :=
  ⟨(a.atlas em).by_arcs em spec a.connect,fun W =>
    ((distance_spec em ((a.atlas em).normal em) spec a.connect).2 W).trans (open_iff W)⟩

include em in
theorem Riemannian.metric_exists (a : Riemannian J) (spec : HasDescriptions X) :
    ∃! d, ByArcs d J :=
  ⟨a.metric em spec,(a.metric_spec em spec).1,fun _ h => h.unique (a.metric_spec em spec).1⟩

include em in
theorem Riemannian.geometry (a : Riemannian J) (spec : HasDescriptions X) (h : ByArcs d J) :
    Intrinsic d ∧ Energy.Atlas d n ∧ ∀ W, IsCutOpenIn d univ W ↔ IsOpen W := by
  have m := (a.atlas em).normal em
  have s := m.surface em
  have r := s.routes em (m.operations em spec) a.connect
  have b := s.separated em r
  rw [h.unique (a.metric_spec em spec).1]
  exact ⟨path_intrinsic em r b,from_curves em r b s.metric,(a.metric_spec em spec).2⟩

include em in
theorem Riemannian.countable [SecondCountableTopology X]
    (a : Riemannian J) (spec : HasDescriptions X) (h : ByArcs d J) :
    ∃ U : ℕ → Set X, Basis d U := by
  obtain ⟨U,hU⟩ := numbered (X := X)
  have m := (a.atlas em).normal em
  have s := m.surface em
  have r := s.routes em (m.operations em spec) a.connect
  rw [h.unique (a.metric_spec em spec).1]
  exact ⟨U,basis_of_numbered em r s hU⟩

include em in
theorem Riemannian.same_distance {K : Set (LocalChart X n)} {D : DistanceData C X}
    (a : Riemannian J) (b : Riemannian K) (spec : HasDescriptions X)
    (u : ∀ F∈J, ∀ B∈K, Preserves id F B ∧ Preserves id B F)
    (h : ByArcs d J) (k : ByArcs D K) : d=D := by
  have A := a.atlas em
  have B := b.atlas em
  apply compatible_distance em A B _ spec a.connect h k
  refine ⟨a.separated,?_,?_,?_,?_⟩
  · intro p
    obtain ⟨F,i,j⟩ := a.covers p
    exact ⟨F,Or.inl i,j⟩
  · rintro F (i|i)
    · exact a.patch F i
    exact b.patch F i
  · rintro F (i|i)
    · exact A.regular F i
    exact B.regular F i
  rintro F (i|i) G (j|j)
  · exact a.overlaps _ i _ j
  · exact (u _ i _ j).1
  · exact (u _ j _ i).2
  exact b.overlaps _ i _ j

end AtlasConstruction
end PhiMeans.ChoiceFree.PHI1.Hausdorff
