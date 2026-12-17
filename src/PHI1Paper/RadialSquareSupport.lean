module

public import PHI1Paper.AntipodalProbability

@[expose] public section

/-! # Continuous radial squares and their actual zero-integral support
No separability or properness is needed: the nonzero locus is one open set.
-/
namespace PHI1Paper.AntipodalProbability
open Set PhiMeans.ChoiceFree BracketedReal ExtendedCutIntegral PHI1ACFree.CompactAnalysis
set_option autoImplicit false
universe u
local notation "C" => CutReal
local notation "Q" => ConstructiveRational
local notation "q" => (ofBase : Q → C)
private local instance (priority := 2500) : IsOrderedRing Q :=
  BracketedReal.orderedRingOfStrictLinearOrder
private local instance (priority := 2500) : NoMaxOrder Q :=
  ⟨fun a => ⟨a+1,lt_add_of_pos_right a ConstructiveRational.zero_lt_fraction_one⟩⟩
private local instance : IsOrderedRing C := FiniteMeasurablePartition.cutOrderedRing
private local instance (priority := 2500) : AddLeftReflectLE C where
  le_of_add_le_add_left {a _ _} h := by
    have H := BracketedReal.add_le_add (le_rfl : -a ≤ -a) h
    simpa only [← _root_.add_assoc, neg_add_cancel, _root_.zero_add] using H
private local instance (priority := 2500) : AddRightReflectLE C where
  le_of_add_le_add_right {a _ _} h := by
    have H := BracketedReal.add_le_add h (le_rfl : -a ≤ -a)
    simpa only [_root_.add_assoc, add_neg_cancel, _root_.add_zero] using H

variable {X : Type u}

/-- The nonzero locus of a nonnegative function with a local lower modulus
is open, using a single rational witness at the point. -/
theorem nonzero_open_of_local_modulus (em : ∀ P : Prop, P ∨ ¬P)
    (d : DistanceData C X) {f : X → C} (hf : ∀ x, 0 ≤ f x)
    (hLocal : ∀ x : X, ∀ η : Q, 0 < η → ∃ r : Q, 0 < r ∧
      ∀ y : X, d.dist x y ≤ q r → f x ≤ f y+q η) :
    IsCutOpenIn d univ {x | f x ≠ 0} := by
  intro x _ hx
  obtain ⟨η,hη,hxη⟩ := hasPositiveLowerBound_of_nonzero_of_em em (hf x) hx
  obtain ⟨r,hr,hR⟩ := hLocal x η hη
  refine ⟨r,hr,fun y _ hxy hy => ?_⟩
  have H := hR y hxy
  rw [hy,_root_.zero_add] at H
  exact lt_irrefl η (H η hxη)

/-- A zero finite integral vanishes at every point of the actual support. -/
theorem zero_on_support [MeasurableSpace X] (em : ∀ P : Prop, P ∨ ¬P)
    (d : DistanceData C X) (μ : CutMeasure X) {f : X → C}
    (hf : ∀ x, 0 ≤ f x) (hm : HasMeasurableCutLowerRays f)
    (hLocal : ∀ x : X, ∀ η : Q, 0 < η → ∃ r : Q, 0 < r ∧
      ∀ y : X, d.dist x y ≤ q r → f x ≤ f y+q η)
    (hF : HasFiniteValue μ f) (hZero : finiteValue em μ f hf hF=0)
    {x : X} (hx : x ∈ cutMeasureSupport d μ) : f x=0 := by
  rcases em (f x=0) with h | h
  · exact h
  · obtain ⟨hE,hNull⟩ := finiteValue_zero_null_nonzero_set em μ hf
      (hm.thresholds em) hF hZero
    exact (hx ⟨{x | f x≠0},hE,nonzero_open_of_local_modulus em d hf hLocal,hNull,h⟩).elim

/-- Measurability of the exact zero set follows directly from openness of
its complement, without constructing a countable dense subset. -/
theorem zero_set_measurable [MeasurableSpace X] (em : ∀ P : Prop, P ∨ ¬P)
    (d : DistanceData C X) (hBorel : CutBorelMeasurable d)
    {f : X → C} (hf : ∀ x, 0 ≤ f x)
    (hLocal : ∀ x : X, ∀ η : Q, 0 < η → ∃ r : Q, 0 < r ∧
      ∀ y : X, d.dist x y ≤ q r → f x ≤ f y+q η) :
    MeasurableSet {x | f x=0} := by
  have H := (hBorel _ (nonzero_open_of_local_modulus em d hf hLocal)).compl
  have he : {x : X | f x≠0}ᶜ = {x | f x=0} := Set.ext (fun x =>
    ⟨fun hn => (em (f x=0)).elim id (fun h => (hn h).elim),fun h hn => hn h⟩)
  rwa [he] at H

/-- Distance to a fixed point is a contraction into the cut real line. -/
theorem distance_contraction (d : DistanceData C X) (z x y : X) :
    cutDistanceData.dist (d.dist z x) (d.dist z y) ≤ d.dist x y := by
  apply (cutDistanceData_dist_le_iff (d.nonnegative x y)).mpr
  constructor
  · exact (d.triangle z y x).trans
      (BracketedReal.add_le_add le_rfl ((d.symmetric y x).trans_le le_rfl))
  · exact d.triangle z x y

/-- Actual Borel measurability of distance; no supplied measurable-observable
certificate appears in the final spherical result. -/
theorem measurable_distance [MeasurableSpace X] (d : DistanceData C X) (hBorel : CutBorelMeasurable d)
    (z : X) : HasMeasurableCutLowerRays (fun x => d.dist z x) := by
  apply measurableCutLowerRays_of_localModulus d
    (fun U hU => hBorel U (fun x _ hx => by
      obtain ⟨r,hr,hR⟩ := hU x hx
      exact ⟨r,hr,fun y _ hy => hR y hy⟩))
  intro x η hη
  refine ⟨η,hη,fun y hxy => ?_⟩
  exact (cutDistanceData_dist_le_iff (ofBase_le_iff.mpr hη.le)).mp
    ((distance_contraction d z x y).trans hxy) |>.1

/-- A bounded distance remains bounded after subtracting a center in the
same interval. -/
theorem shifted_distance_abs_le (d : DistanceData C X) (z x : X)
    {L H : C} (hL : 0 ≤ L) (hH : 0 ≤ H) (hHL : H ≤ L)
    (hBound : d.dist z x ≤ L) : cutAbs (d.dist z x-H) ≤ L := by
  apply (cutAbs_le_iff hL).mpr
  refine ⟨(sub_le_self _ hH).trans hBound,?_⟩
  rw [neg_sub]
  exact (sub_le_self _ (d.nonnegative z x)).trans hHL

/-- A uniform finite bound for the centered square. -/
theorem shifted_square_le (d : DistanceData C X) (z x : X)
    {L H : C} (hL : 0 ≤ L) (hH : 0 ≤ H) (hHL : H ≤ L)
    (hBound : d.dist z x ≤ L) :
    (d.dist z x-H)*(d.dist z x-H) ≤ L*L := by
  have h := shifted_distance_abs_le d z x hL hH hHL hBound
  rw [← cutAbs_mul_self]
  exact (cut_mul_le_mul_left h (cutAbs_nonneg _)).trans (cut_mul_le_mul_right h hL)

/-- A centered square of a bounded radial distance has a local modulus
proved from the metric triangle inequality and scalar multiplication bound. -/
theorem shifted_square_local_modulus (d : DistanceData C X) (z : X)
    {L H : C} (hL : 0 ≤ L) (hH : 0 ≤ H) (hHL : H ≤ L)
    (hBound : ∀ x, d.dist z x ≤ L) :
    ∀ x : X, ∀ η : Q, 0 < η → ∃ r : Q, 0 < r ∧
      ∀ y : X, d.dist x y ≤ q r →
        (d.dist z x-H)*(d.dist z x-H) ≤
          (d.dist z y-H)*(d.dist z y-H)+q η := by
  intro x η hη
  obtain ⟨r,hr,hSmall⟩ := UniformSimpleApproximation.exists_scalar_mul_tolerance (L+L) hη
  refine ⟨r,hr,fun y hxy => ?_⟩
  have hShift : cutDistanceData.dist (d.dist z x-H) (d.dist z y-H) ≤ d.dist x y := by
    have he : d.dist z x-H-(d.dist z y-H)=d.dist z x-d.dist z y := by ring
    change cutAbs (d.dist z x-H-(d.dist z y-H)) ≤ _
    rw [he]
    exact distance_contraction d z x y
  have hx := shifted_distance_abs_le d z x hL hH hHL (hBound x)
  have hy := shifted_distance_abs_le d z y hL hH hHL (hBound y)
  have hNorm := (cutDistanceData_mul_dist_le (d.dist z x-H) (d.dist z x-H)
    (d.dist z y-H) (d.dist z y-H)).trans
    (BracketedReal.add_le_add
      ((cut_mul_le_mul_left hShift (cutAbs_nonneg _)).trans
        (cut_mul_le_mul_right hx (d.nonnegative x y)))
      ((cut_mul_le_mul_right hShift (cutAbs_nonneg _)).trans
        (cut_mul_le_mul_left hy (d.nonnegative x y))))
  have hNorm' : cutDistanceData.dist ((d.dist z x-H)*(d.dist z x-H))
      ((d.dist z y-H)*(d.dist z y-H)) ≤ q η := by
    apply hNorm.trans
    have he : L*d.dist x y+d.dist x y*L = (L+L)*d.dist x y := by ring
    rw [he]
    exact (cut_mul_le_mul_left hxy (BracketedReal.add_nonneg hL hL)).trans
      ((cut_mul_le_mul_right (le_cutAbs (L+L)) (ofBase_le_iff.mpr hr.le)).trans hSmall)
  exact ((cutDistanceData_dist_le_iff (ofBase_le_iff.mpr hη.le)).mp hNorm').1

end PHI1Paper.AntipodalProbability
