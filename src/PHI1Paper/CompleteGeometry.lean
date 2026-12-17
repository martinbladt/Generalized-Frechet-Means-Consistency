module
public import PHI1Paper.CompleteBalls
public import PHI1Paper.VariationResults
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


namespace Rinow
open CountableCharts SquareIndexing LengthConverse PHI1Paper.FiniteCoordinateCompactness
variable {U : ℕ → Set X} {p q : X} {R S : C}

open Track LocalFlow
variable {n : ℕ} {c : C} {A : (C → X) → C → Prop}

include em in
theorem hopf_rinow_graphs (l : Intrinsic d) (basis : Basis d U) (loc : ∀ x, CompactAt d x)
    (comp : CompleteGraphs d) :
    BallCompact d ∧ (∀ x y, ∃ G, SegmentGraph d x y G) ∧
    ∀ x, (∀ R, ∃ y, R≤d.dist x y) → ∃ G, RayGraph d x G := by
  have k := proper_graphs em l basis loc comp
  exact ⟨k,segment_graph em k l basis,fun _ u => ray_graph em k l basis u⟩

include em in
theorem hopf_rinow (l : Intrinsic d) (basis : Basis d U) (loc : ∀ x, CompactAt d x)
    (comp : Complete d) (spec : HasDescriptions X) :
    BallCompact d ∧ Joined d ∧
    ∀ x, (∀ R, ∃ y, R≤d.dist x y) →
      ∃ γ : C → X, γ 0=x ∧ ∀ s t : C, 0≤s → s≤t → d.dist (γ s) (γ t)=t-s := by
  have k := proper em l basis loc comp spec
  exact ⟨k,joined em k l basis spec,fun _ u => ray em k l basis u spec⟩

include em in
theorem bisector_of_complete (l : Intrinsic d) (basis : Basis d U)
    (comp : CompleteGraphs d) (h : RegularCharts d n) (ne : p≠q) (hc : 0≤c) :
    letI : MeasurableSpace X := cutBorelSpace d
    MeasurableSet (bisector d p q) ∧
      (∀ δ b : C, 0<δ → 0<b → Budget d n c (bisector d p q) δ b) ∧
      ¬Lower d n c (bisector d p q) 0 := by
  have a := (neighborhoods (weaker h)).patch em
  have k := proper_graphs em l basis (fun x => (a x).compact_at em) comp
  exact local_bisector_outer em k l (comparison em h) (a p) ne hc

theorem variation_proper (r : Routes A) (a : VariationRoutes A n)
    (basis : Basis (variationMetric em r a) U) (comp : CompleteGraphs (variationMetric em r a)) :
    BallCompact (variationMetric em r a) := by
  have m := reduce_pullback em (from_variations a)
  have sep := (gauss_charts (to_normal m) r).separated em
  have h := regular_routes em r sep m
  have b := (neighborhoods (weaker h)).patch em
  exact proper_graphs em (path_intrinsic em r sep) basis (fun x => (b x).compact_at em) comp

theorem variation_null [MeasurableSpace X] (r : Routes A) (a : VariationRoutes A n)
    (basis : Basis (variationMetric em r a) U) (comp : CompleteGraphs (variationMetric em r a))
    (borel : CutBorelMeasurable (variationMetric em r a))
    (H : Supplied (variationMetric em r a) n c) (ne : p≠q) (hc : 0≤c) :
    MeasurableSet (bisector (variationMetric em r a) p q) ∧
    H.mass (bisector (variationMetric em r a) p q)=some 0 :=
  variation_bisector em r a borel H (variation_proper em r a basis comp) ne hc

theorem variation_null_seq [MeasurableSpace X] (r : Routes A) (a : VariationRoutes A n)
    (basis : Basis (variationMetric em r a) U) (comp : Complete (variationMetric em r a))
    (spec : HasDescriptions X) (borel : CutBorelMeasurable (variationMetric em r a))
    (H : Supplied (variationMetric em r a) n c) (ne : p≠q) (hc : 0≤c) :
    MeasurableSet (bisector (variationMetric em r a) p q) ∧
    H.mass (bisector (variationMetric em r a) p q)=some 0 :=
  variation_null em r a basis (to_graphs comp spec) borel H ne hc

end Rinow

end PhiMeans.ChoiceFree.PHI1.Hausdorff
