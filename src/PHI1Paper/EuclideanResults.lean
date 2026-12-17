module
public import PHI1Paper.FlatRoutes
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



theorem flat_complete (n : ℕ) : CompleteCharts (flatPaths n) n := by
  intro p
  refine ⟨fun v => p+v,⟨_,_,flat_gauss p CutAtomCompletion.one_positive⟩,?_,?_⟩
  · intro v t _
    refine ⟨1,1,ConstructiveRational.zero_lt_fraction_one,CutAtomCompletion.one_positive,?_⟩
    intro s u _ _ _ le
    let x := p+s • v
    let y := p+u • v
    have e : norm (y-x)=(u-s)*norm v :=
      ((euclid n).symmetric y x).trans (parallel p v le)
    have r := add_pos_of_nonneg_of_pos (norm_nonnegative (y-x)) CutAtomCompletion.one_positive
    exact ⟨_,_,_,flat_gauss x r,add_sub_cancel _ _,e,
      e.symm.trans_le (le_add_of_nonneg_right CutAtomCompletion.one_positive.le)⟩
  · intro v
    refine ⟨1,1,ConstructiveRational.zero_lt_fraction_one,CutAtomCompletion.one_positive,?_⟩
    intro x y _ _
    exact ⟨_,flat_trip.mpr (translated p x y).le,(one_mul _).symm.le⟩

def flatFlip (z : Tangent n) : Tangent n ≃ Tangent n where
  toFun x := z+(z-x)
  invFun x := z+(z-x)
  left_inv x := by dsimp only; rw [sub_add_cancel_left,neg_sub,add_sub_cancel]
  right_inv x := by dsimp only; rw [sub_add_cancel_left,neg_sub,add_sub_cancel]

theorem flat_symmetries (n : ℕ) : RouteSymmetries (flatPaths n) := by
  intro z
  refine ⟨flatFlip z,1,?_,(flatFlip z).left_inv,?_,CutAtomCompletion.one_positive,?_⟩
  · intro x y l k
    apply flat_trip.mpr
    change (euclid n).dist (z+(z-x)) (z+(z-y))≤l
    rw [translated]
    change norm (z-x-(z-y))≤l
    rw [sub_sub_sub_cancel_left]
    exact ((euclid n).symmetric y x).trans_le (flat_trip.mp k)
  · change z+(z-z)=z
    rw [sub_self,_root_.add_zero]
  · intro x _ e
    change z+(z-x)=x at e
    have k : z-x+(z-x)=0 := by
      rw [←add_sub_assoc,_root_.add_comm (z-x) z,e,sub_self]
    have w : z-x=0 := by
      funext i
      have l := congrFun k i
      change (z-x) i+(z-x) i=0 at l
      have t := congrArg (fun r : C => cutHalf*r) l
      rwa [mul_add,cutHalf_mul_add_self,mul_zero] at t
    exact (sub_eq_zero.mp w).symm

include em in
theorem euclidean_intrinsic (n : ℕ) : LengthConverse.Intrinsic (euclid n) := by
  have t := path_intrinsic em (flat_routes n) ((flat_complete n).charts.separated em)
  rwa [flat_metric] at t

include em in
theorem euclidean_atlas (n : ℕ) : NormalAtlas (euclid n) n := by
  have t := (flat_complete n).atlas em (flat_routes n) ((flat_complete n).charts.separated em)
  rwa [flat_metric] at t

include em in
theorem euclidean_geometry (n : ℕ) :
    NormalNeighborhoods (euclid n) n ∧ LocalMidpoints (euclid n) ∧ IsolatedSymmetries (euclid n) := by
  have a := (flat_convex n).charts (flat_routes n)
  have f := a.normal em (flat_routes n)
  have g := (flat_convex n).midpoints em (flat_routes n) (a.separated em)
  have h := (flat_symmetries n).isolated em (flat_routes n) (a.separated em)
  rw [flat_metric] at f g h
  exact ⟨f,g,h⟩

variable {c : C} {P Q₀ : Tangent n}

include em in
theorem euclidean_outer (ne : P≠Q₀) (hc : 0≤c) :
    letI : MeasurableSpace (Tangent n) := cutBorelSpace (euclid n)
    MeasurableSet (bisector (euclid n) P Q₀) ∧
      (∀ δ b : C, 0<δ → 0<b → Budget (euclid n) n c (bisector (euclid n) P Q₀) δ b) ∧
      ¬Lower (euclid n) n c (bisector (euclid n) P Q₀) 0 :=
  bisector_outer_zero em (euclidean_atlas em n) (euclidean_intrinsic em n) ne hc

include em in
theorem euclidean_bisector (ne : P≠Q₀) (hc : 0≤c) :
    letI : MeasurableSpace (Tangent n) := cutBorelSpace (euclid n)
    ∀ H : Supplied (euclid n) n c, MeasurableSet (bisector (euclid n) P Q₀) ∧
      H.mass (bisector (euclid n) P Q₀)=some 0 := by
  letI : MeasurableSpace (Tangent n) := cutBorelSpace (euclid n)
  exact fun H => grid_bisector em (euclidean_atlas em n) (euclidean_intrinsic em n)
    (cutBorelSpace_open_measurable _) hc H ne

include em in
theorem euclidean_windows [MeasurableSpace (Tangent n)] (H : Supplied (euclid n) n c)
    (hc : 0≤c) (z : Tangent n) : FiniteWindows H z :=
  local_symmetric_finite em (euclidean_intrinsic em n) (euclidean_geometry em n).1
    (euclidean_geometry em n).2.1 (euclidean_geometry em n).2.2 H hc z

theorem euclidean_mean (z : Tangent n) (hc : 0≤c) :
    let d := euclid n
    letI : MeasurableSpace (Tangent n) := cutBorelSpace d
    ∀ (H : Supplied d n c) (μ : CutMeasure (Tangent n)) (ρ φ : C → C),
    HasPositiveLowerBound μ.total →
    (∀ t, 0≤t → 0≤ρ t) → (∀ t, 0≤t → 0≤φ t) →
    StrictAntiOn ρ (metricDistanceInterval d) → StrictMonoOn φ (Ici 0) →
    HasCoherentWindowDensity μ
      (H.volume em (euclidean_windows em H hc z)).windows
      (fun x => ρ (d.dist z x)) →
    (∀ y, HasFiniteValue μ (fun x => φ (d.dist y x))) →
    radialMinimizers μ d φ = {z} :=
  local_symmetric_mean em z (euclidean_intrinsic em n) (euclidean_geometry em n).1
    (euclidean_geometry em n).2.1 (euclidean_geometry em n).2.2 hc


end PhiMeans.ChoiceFree.PHI1.Hausdorff
