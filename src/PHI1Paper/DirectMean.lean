module
public import PHI1Paper.OuterMean
public import PHI1Paper.EuclideanResults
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

open CutEuclidean PHI1Paper.FiniteCoordinateCompactness
variable {n : ℕ} {p : X} {f : Tangent n → X}



/-- A direct lower-integral formulation at the Hausdorff outer measure.
There is no global measure-existence premise. The finite law and its
eventwise density equation must still be supplied. -/
def CenterConclusion (d : DistanceData C X) (p : X) (n : ℕ) (c : C) :=
    letI : MeasurableSpace X := cutBorelSpace d
    ∀ (μ : CutMeasure X) (ρ φ : C → C),
    HasPositiveLowerBound μ.total →
    (∀ t, 0≤t → 0≤ρ t) → (∀ t, 0≤t → 0≤φ t) →
    StrictAntiOn ρ (range (d.dist p)) → StrictMonoOn φ (Ici 0) →
    ExtendedDensity μ (Lower d n c) (fun x => ρ (d.dist p x)) →
    (∀ y, HasFiniteValue μ (fun x => φ (d.dist y x))) →
    radialMinimizers μ d φ = {p}

include em in
theorem local_outer_mean (z : X) (length : LengthConverse.Intrinsic d)
    (a : NormalNeighborhoods d n) (con : LocalMidpoints d) (sy : IsolatedSymmetries d)
    (c : C) : CenterConclusion d z n c :=
  outer_mean em z length (a.locally_compact em) (a.opposites em)
    (local_reflections_of_isolated em length (a.locally_compact em) con sy) n c

theorem curve_outer_mean {A : (C → X) → C → Prop} (z : X) (r : Routes A) (a : ConvexCharts A n)
    (i : RouteSymmetries A) (c : C) : CenterConclusion (curveMetric em r a) z n c :=
  local_outer_mean em z (path_intrinsic em r _) ((a.charts r).normal em r)
    (a.midpoints em r _) (i.isolated em r _) c

include em in
theorem euclidean_outer_mean (z : Tangent n) (c : C) : CenterConclusion (euclid n) z n c :=
  local_outer_mean em z (euclidean_intrinsic em n) (euclidean_geometry em n).1
    (euclidean_geometry em n).2.1 (euclidean_geometry em n).2.2 c

theorem CenterConclusion.supplied {c : C} (h : CenterConclusion d p n c) :
    letI : MeasurableSpace X := cutBorelSpace d
    ∀ (H : Supplied d n c) (μ : CutMeasure X) (ρ φ : C → C),
    HasPositiveLowerBound μ.total →
    (∀ t, 0≤t → 0≤ρ t) → (∀ t, 0≤t → 0≤φ t) →
    StrictAntiOn ρ (range (d.dist p)) → StrictMonoOn φ (Ici 0) →
    ExtendedDensity μ (fun S => below (H.mass S)) (fun x => ρ (d.dist p x)) →
    (∀ y, HasFiniteValue μ (fun x => φ (d.dist y x))) →
    radialMinimizers μ d φ = {p} := by
  letI : MeasurableSpace X := cutBorelSpace d
  intro H μ ρ φ m a b i j k
  exact h μ ρ φ m a b i j ((supplied_density_iff H).mp k)


end PhiMeans.ChoiceFree.PHI1.Hausdorff
