module
public import PHI1Paper.AtlasTransitions
public import PHI1Paper.AtlasTensor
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




namespace CoordinateAtlas
open Energy CutEuclidean Track LocalFlow LengthConverse
set_option maxHeartbeats 4900000
set_option maxRecDepth 8200
variable {n : ℕ} {p q : X} {r s t u h l k δ σ τ ε : C}
local notation "E" => Tangent n

variable {J : Set (Frame X n)} {O : Set X → Prop}
  {f g : Frame X n} {γ η : C → X}

open Rinow CountableCharts
variable {U : ℕ → Set X} {c : C}

/-- A system of centred Riemannian coordinate balls. Neither paths
nor a distance function are parameters of this structure. -/
structure MetricCharts (J : Set (Frame X n)) (O : Set X → Prop) : Prop where
  separated : ∀ x y, x≠y → ∃ U V, O U ∧ O V ∧ x∈U ∧ y∈V ∧ ∀ z, z∈U → z∈V → False
  covers : ∀ p, ∃ f∈J, f.put 0=p
  patch : ∀ f∈J, PatchData O f
  tensor : ∀ f∈J, ∃ G D H, Field f G D H
  overlaps : ∀ f∈J, ∀ g∈J, Transition f g

include em in
theorem MetricCharts.system (m : MetricCharts J O) : Charts J O := by
  refine ⟨m.separated,m.covers,m.patch,?_,m.overlaps⟩
  intro f j
  obtain ⟨_,_,_,a⟩ := m.tensor f j
  exact a.laws em

include em in
theorem MetricCharts.operations (m : MetricCharts J O) (spec : HasDescriptions X) :
    Pieces (Paths J) :=
  pieces em spec (m.system em).supply (m.system em).norms

include em in
theorem MetricCharts.surface (m : MetricCharts J O) : Surface (Paths J) n O := by
  have a := m.system em
  refine ⟨m.separated,fun _ _ v _ o => Paths.open_preimage em a v o,?_⟩
  intro p
  obtain ⟨f,j,e⟩ := m.covers p
  obtain ⟨G,D,H,b⟩ := m.tensor f j
  have i := m.patch _ j
  obtain ⟨K,k⟩ := b.regular em i.size
  refine ⟨_,_,_,_,_,_,_,e,k,b.metric em,coordinates em a j,i.continuous,?_⟩
  intro δ d
  have z : norm (0 : E)<f.radius := ((norm_eq_zero_iff _).mpr rfl).trans_lt i.size
  obtain ⟨V,v,w,h⟩ := i.interior 0 z δ d
  rw [e] at w
  refine ⟨V,v,w,?_⟩
  intro y hy
  obtain ⟨x,_,u,g⟩ := h y hy
  rw [sub_zero] at u
  exact ⟨x,u,g⟩

/-- The distance is defined by the chart data, without selecting
a preferred chart, a sequence of curves or a family of minimizers. -/
def distance (m : MetricCharts J O) (spec : HasDescriptions X) (con : Connected O) :=
  intrinsicMetric em (m.surface em) (m.operations em spec) con

theorem distance_spec (m : MetricCharts J O) (spec : HasDescriptions X) (con : Connected O) :
    let d := distance em m spec con
    ByLength d (Paths J) n ∧ (∀ W, IsCutOpenIn d univ W ↔ Generated O W) :=
  riemannian_distance em (m.surface em) (m.operations em spec) con

theorem bisectors (m : MetricCharts J O) (spec : HasDescriptions X) (con : Connected O)
    (base : Numbered O U) (comp : Complete (distance em m spec con))
    (ne : p≠q) (hc : 0≤c) :
    let d := distance em m spec con
    letI : MeasurableSpace X := cutBorelSpace d
    (∀ δ t : C, 0<δ → 0<t → Budget d n c (bisector d p q) δ t) ∧
    ∀ H : Supplied d n c, MeasurableSet (bisector d p q) ∧ H.mass (bisector d p q)=some 0 :=
  riemannian_bisector em (m.surface em) (m.operations em spec) con base (to_graphs comp spec) ne hc

theorem proper_metric (m : MetricCharts J O) (spec : HasDescriptions X) (con : Connected O)
    (base : Numbered O U) (comp : Complete (distance em m spec con)) :
    BallCompact (distance em m spec con) := by
  have s := m.surface em
  have a := s.routes em (m.operations em spec) con
  have b := s.separated em a
  exact complete_proper em (path_intrinsic em a b) (from_curves em a b s.metric)
    (basis_of_numbered em a s base) (to_graphs comp spec)

section
variable {J' : Set (Frame X n)}

include em in
theorem same (m : MetricCharts J O) (u : MetricCharts J' O) (sub : J ⊆ J') :
    SameTensor (Paths J) (Paths J') n := by
  intro p
  obtain ⟨f,j,e⟩ := m.covers p
  obtain ⟨G,D,H,b⟩ := m.tensor f j
  obtain ⟨K,k⟩ := b.regular em (m.patch _ j).size
  exact ⟨_,_,_,_,_,_,_,e,k,b.metric em,coordinates em (m.system em) j,
    coordinates em (u.system em) (sub j)⟩

theorem enlargement (m : MetricCharts J O) (u : MetricCharts J' O) (sub : J ⊆ J')
    (spec : HasDescriptions X) (con : Connected O) :
    (distance em m spec con).dist=(distance em u spec con).dist := by
  have a := (m.surface em).routes em (m.operations em spec) con
  have b := (u.surface em).routes em (u.operations em spec) con
  exact canonical_distance em a ((m.surface em).separated em a) b ((u.surface em).separated em b)
    (same em m u sub)
end

end CoordinateAtlas
end PhiMeans.ChoiceFree.PHI1.Hausdorff
