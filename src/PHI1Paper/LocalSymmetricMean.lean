module
public import PHI1Paper.PatchVolume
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



include em in
theorem reflection_windows [MeasurableSpace X] {c : C}
    (loc : ∀ z, LengthConverse.CompactAt d z) (length : LengthConverse.Intrinsic d)
    (opp : LocalOpposites d) (sy : LocalReflections d)
    (H : Supplied d n c) (hc : 0≤c) (patch : Patch d p n) : FiniteWindows H p :=
  patch_windows em H hc (homogeneous_of_reflections em loc length opp sy)
    (reflections_proper em loc length opp sy) patch

include em in
theorem local_invariant_mean (z : X) (length : LengthConverse.Intrinsic d)
    (loc : ∀ x, LengthConverse.CompactAt d x) (opp : LocalOpposites d) (sy : LocalReflections d) :
    letI : MeasurableSpace X := cutBorelSpace d
    ∀ (D : CutCoherentWindowMeasures X), D.admitted=cutMetricWindowSets d z →
    IsometryInvariant d D → ∀ (μ : CutMeasure X) (ρ φ : C → C),
    HasPositiveLowerBound μ.total →
    (∀ t, 0≤t → 0≤ρ t) → (∀ t, 0≤t → 0≤φ t) →
    StrictAntiOn ρ (metricDistanceInterval d) → StrictMonoOn φ (Ici 0) →
    HasCoherentWindowDensity μ D
      (fun x => ρ (d.dist z x)) →
    (∀ y, HasFiniteValue μ (fun x => φ (d.dist y x))) →
    radialMinimizers μ d φ = {z} := by
  let : MeasurableSpace X := cutBorelSpace d
  intro D ad inv μ ρ φ mass hr hf dec inc law fin
  have proper := reflections_proper em loc length opp sy
  have borel := cutBorelSpace_open_measurable d
  have compact : ∀ k, HasFiniteCutOpenSubcovers.{0,0} d (cutIntegerClosedBall d z k) :=
    fun k => proper z _ (ofBase_le_iff.mpr (by rw [Nat.cast_succ];exact add_nonneg (constructiveRational_natCast_nonnegative _) ConstructiveRational.zero_lt_fraction_one.le))
  apply symm_of_strictProfiles_cutBorelMetricSwaps em d z μ D ad ρ φ
    hr hf dec inc law ?_ ?_ fin
  · intro y ne
    obtain ⟨R⟩ := reflection_swaps em loc length opp sy ne
    exact ⟨R,IsometryInvariant.covariant em ad inv R.equiv R.borel_measurable.1 R.isometry⟩
  · obtain ⟨w,hw⟩ := cutMeasureSupport_nonempty_of_proper d μ em borel z compact mass
    rcases em (w=z) with e|e
    · exact invariant_ball_positive em D ad inv μ borel hr dec law hw (Equiv.refl _)
        (fun _ _ => rfl) (fun _ a => a) e
    · obtain ⟨R⟩ := reflection_swaps em loc length opp sy e
      exact invariant_ball_positive em D ad inv μ borel hr dec law hw R.equiv R.isometry
        R.borel_measurable.1 R.competitor



theorem volume_invariant [MeasurableSpace X] {c : C} (V : Volume d z n c)
    (borel : ∀ T : X ≃ X, (∀ a b, d.dist (T a) (T b)=d.dist a b) → Measurable T) :
    IsometryInvariant d V.windows := by
  intro T iso K k h
  have ht := congrArg FiniteOrderedMeasure.total (V.covariant T (borel T iso) iso K k)
  exact ht

include em in
theorem local_hausdorff_mean {c : C} (z : X)
    (length : LengthConverse.Intrinsic d) (loc : ∀ x, LengthConverse.CompactAt d x)
    (opp : LocalOpposites d) (sy : LocalReflections d) (patch : Patch d z n) (hc : 0≤c) :
    letI : MeasurableSpace X := cutBorelSpace d
    ∀ (H : Supplied d n c) (μ : CutMeasure X) (ρ φ : C → C),
    HasPositiveLowerBound μ.total →
    (∀ t, 0≤t → 0≤ρ t) → (∀ t, 0≤t → 0≤φ t) →
    StrictAntiOn ρ (metricDistanceInterval d) → StrictMonoOn φ (Ici 0) →
    HasCoherentWindowDensity μ
      (H.volume em (reflection_windows em loc length opp sy H hc patch)).windows
      (fun x => ρ (d.dist z x)) →
    (∀ y, HasFiniteValue μ (fun x => φ (d.dist y x))) →
    radialMinimizers μ d φ = {z} := by
  let : MeasurableSpace X := cutBorelSpace d
  intro H
  let V := H.volume em (reflection_windows em loc length opp sy H hc patch)
  exact local_invariant_mean em z length loc opp sy V.windows rfl
    (volume_invariant V (fun T i => (cutBorel_isometryEquiv_measurable d d T i).1))


end PhiMeans.ChoiceFree.PHI1.Hausdorff
