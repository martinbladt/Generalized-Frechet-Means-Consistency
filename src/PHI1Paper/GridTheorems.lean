module
public import PHI1Paper.GridVolume
public import PHI1Paper.Native.Geometry.ChoiceFreeCutRationalGrid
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


variable {q : X} {c : C}

include em in
theorem window_grid [MeasurableSpace X] (borel : CutBorelMeasurable d)
    (vol : Volume d z n c) (hc : 0≤c)
    (nb : Nonbranching d) (exp : Radial d p f) (ne : p≠q) :
    vol.Null (bisector d p q) := by
  refine ⟨bisector_measurable em borel p q,?_⟩
  intro K hK
  obtain ⟨R,hr,h⟩ := cutMetricWindowSets_boundedFrom d z hK p
  have sub : bisector d p q ∩ K ⊆ boundedBisector d p q R :=
    fun x hx => ⟨(d.symmetric p x).trans_le (h x hx.2),hx.1⟩
  apply BracketedReal.le_antisymm _ ((vol.restrict K hK).nonnegative _ _)
  apply CutScalars.nonpos_of_no_positive_lower
  rintro ⟨a,ha,v⟩
  let t := (vol.restrict K hK).value (bisector d p q) (bisector_measurable em borel p q)
  have zero : t.lower 0 := t.downward ha.le v
  exact bounded_null_grid em hc nb exp ne R hr
    (lower_mono sub ((vol.spec _ hK _ _ 0).mp zero))


include em in
theorem grid_windows [MeasurableSpace X] (a : NormalAtlas d n)
    (length : LengthConverse.Intrinsic d) (hc : 0≤c) (H : Supplied d n c) (z : X) :
    FiniteWindows H z := by
  obtain ⟨_,h,_⟩ := a z
  exact finite_from_grid em H hc (h.radial em (opposites_of_atlas em a)
    (proper_of_atlas em a length) length)

include em in
theorem grid_bisector [MeasurableSpace X] (a : NormalAtlas d n)
    (length : LengthConverse.Intrinsic d) (borel : CutBorelMeasurable d)
    (hc : 0≤c) (H : Supplied d n c) (ne : p≠q) :
    MeasurableSet (bisector d p q) ∧ H.mass (bisector d p q)=some 0 := by
  obtain ⟨_,h,_⟩ := a p
  have proper := proper_of_atlas em a length
  have opp := opposites_of_atlas em a
  have rad := h.radial em opp proper length
  have nb := nonbranching_of_local em proper (divide_chord em proper length) opp
  have w := finite_from_grid em H hc rad
  exact ⟨bisector_measurable em borel p q,global_null em H borel w
    (window_grid em borel (H.volume em w) hc nb rad ne)⟩

include em in
theorem grid_symm (z : X) (length : LengthConverse.Intrinsic d)
    (s : DifferentialSymmetry d n) (hc : 0≤c) :
    letI : MeasurableSpace X := cutBorelSpace d
    ∀ (H : Supplied d n c) (μ : CutMeasure X) (ρ φ : C → C),
    HasPositiveLowerBound μ.total →
    (∀ t, 0≤t → 0≤ρ t) → (∀ t, 0≤t → 0≤φ t) →
    StrictAntiOn ρ (metricDistanceInterval d) → StrictMonoOn φ (Ici 0) →
    HasCoherentWindowDensity μ (H.volume em (grid_windows em (s.reflections em).atlas length hc H z)).windows
      (fun x => ρ (d.dist z x)) →
    (∀ y, HasFiniteValue μ (fun x => φ (d.dist y x))) →
    radialMinimizers μ d φ = {z} := by
  let : MeasurableSpace X := cutBorelSpace d
  intro H μ ρ φ mass hr hf dec inc law fin
  let D := H.volume em (grid_windows em (s.reflections em).atlas length hc H z)
  have proper := proper_of_atlas em (s.reflections em).atlas length
  have borel := cutBorelSpace_open_measurable d
  have compact : ∀ k, HasFiniteCutOpenSubcovers.{0,0} d (cutIntegerClosedBall d z k) :=
    fun k => proper z _ (ofBase_le_iff.mpr (by rw [Nat.cast_succ];exact add_nonneg (constructiveRational_natCast_nonnegative _) ConstructiveRational.zero_lt_fraction_one.le))
  apply symm_of_strictProfiles_cutBorelMetricSwaps em d z μ D.windows rfl ρ φ
    hr hf dec inc law ?_ ?_ fin
  · intro y ne
    obtain ⟨R⟩ := s.exchange em length z y ne
    exact ⟨R,D.covariant R.equiv R.borel_measurable.1 R.isometry⟩
  · obtain ⟨w,hw⟩ := cutMeasureSupport_nonempty_of_proper d μ em borel z compact mass
    rcases em (w=z) with e|e
    · exact ball_positive em D μ borel hr dec law hw (Equiv.refl _)
        (fun _ _ => rfl) (fun _ a => a) e
    · obtain ⟨R⟩ := s.exchange em length z w e
      exact ball_positive em D μ borel hr dec law hw R.equiv R.isometry
        R.borel_measurable.1 R.competitor


end PhiMeans.ChoiceFree.PHI1.Hausdorff
