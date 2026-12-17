module
public import PHI1Paper.UnlimitedIntervals
public import PHI1Paper.RayConverse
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


namespace Track
open CountableCharts
variable {p : X} {K : Set X} {T : Set C} {U : ℕ → Set X} {t : C}

/-- Isometric ray as a functional relation on the nonnegative half-line. -/
structure RayGraph (d : DistanceData C X) (p : X) (G : C → X → Prop) : Prop where
  unique : ∀ t, 0≤t → ∃! x, G t x
  initial : G 0 p
  unitSpeed : ∀ {s t x z}, 0≤s → s≤t → G s x → G t z → d.dist x z=t-s

include em in
theorem ray_graph (proper : BallCompact d) (length : LengthConverse.Intrinsic d)
    (basis : Basis d U) (hu : ∀ R, ∃ y, R≤d.dist p y) :
    ∃ G, RayGraph d p G := by
  let G := graphAt d p U {x | Unlimited d p x}
  have f := unbounded_family em proper (divide_chord em proper length) hu
  have u (t : C) (ht : 0≤t) : ∃! x, G t x := f.unique_at em basis proper trivial ht
  refine ⟨G,u,?_,fun _ st a b => f.speed em basis proper st a b⟩
  obtain ⟨x,g,_⟩ := u 0 le_rfl
  exact ((d.eq_zero_iff p x).mp g.2).symm ▸ g

include em in
theorem ray (proper : BallCompact d) (length : LengthConverse.Intrinsic d)
    (basis : Basis d U) (hu : ∀ R, ∃ y, R≤d.dist p y) (hx : HasDescriptions X) :
    ∃ γ : C → X, γ 0=p ∧ ∀ s t : C, 0≤s → s≤t → d.dist (γ s) (γ t)=t-s := by
  obtain ⟨G,h⟩ := ray_graph em proper length basis hu
  obtain ⟨γ,hγ⟩ := actual em hx G p
  have u (t : C) (pt : 0≤t) := hγ t (h.unique t pt)
  exact ⟨γ,(h.unique 0 le_rfl).unique (u 0 le_rfl) h.initial,
    fun s t a b => h.unitSpeed a b (u s a) (u t (a.trans b))⟩

include em in
theorem rational_ray (proper : BallCompact d) (length : LengthConverse.Intrinsic d)
    (basis : Basis d U) (hu : ∀ R, ∃ y, R≤d.dist p y) (hx : HasDescriptions X) :
    ∃ r, IsCutUnitRationalRay d r := by
  obtain ⟨γ,_,g⟩ := ray em proper length basis hu hx
  refine ⟨fun t => γ (ofBase t.val),?_⟩
  intro s t st
  rw [g _ _ (ofBase_le_iff.mpr s.property) (ofBase_le_iff.mpr st),
    sub_eq_add_neg,sub_eq_add_neg,ofBase_add,ofBase_neg]

include em in
theorem ray_growth (proper : BallCompact d) (length : LengthConverse.Intrinsic d)
    (basis : Basis d U) (hu : ∀ R, ∃ y, R≤d.dist p y) (hx : HasDescriptions X)
    (φ : C → C) (hφ : AdmissibleLoss φ) :
    letI : MeasurableSpace X := cutBorelSpace d
    (∀ μ : CutMeasure X, μ.total = 1 → FiniteSomewhere μ d φ → ∀ x, FiniteAt μ d φ x) →
      FiniteGrowthLoss φ := by
  obtain ⟨r,h⟩ := rational_ray em proper length basis hu hx
  letI : MeasurableSpace X := cutBorelSpace d
  exact lemFinite_converse_on_Borel_ray em d r h φ hφ

end Track

end PhiMeans.ChoiceFree.PHI1.Hausdorff
