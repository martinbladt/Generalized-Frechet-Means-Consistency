module
public import PHI1Paper.FiniteAgreement
public import PHI1Paper.DirectMean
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



variable [MeasurableSpace X] {μ : CutMeasure X} {g : X → C} {c : C}

include em in
theorem finite_area (M : CutMeasure X) (hg : ∀ x, 0≤g x) :
    extendedArea (fun E r => ∃ h : MeasurableSet E, (M.value E h).lower r) g univ =
    lowerIntegral M g := by
  apply Restricted.integral em _ measurableSet_univ hg
  intro S e
  rw [inter_univ]
  funext r
  apply propext
  exact ⟨fun ⟨_,i⟩ => i,fun i => ⟨e,i⟩⟩

theorem Volume.restricted (V : Volume d p n c) (E : Set X) (e : E∈cutMetricWindowSets d p) :
    Restricted (Lower d n c) E (V.restrict E e) := by
  intro S a
  exact funext fun r => propext (V.spec E e S a r).symm

include em in
theorem Volume.area (V : Volume d p n c) (E : Set X) (e : E∈cutMetricWindowSets d p)
    (hg : ∀ x, 0≤g x) :
    extendedArea (Lower d n c) g E=lowerIntegral (V.restrict E e) g :=
  (V.restricted E e).integral em e.1 hg

include em in
theorem Volume.toWindows (V : Volume d p n c) (hg : ∀ x, 0≤g x)
    (h : ExtendedDensity μ (Lower d n c) g) : HasCoherentWindowDensity μ V.windows g := by
  intro E e
  exact (V.area em E e hg).symm.trans (h E e.1)

theorem Supplied.toWindows (H : Supplied d n c) (w : FiniteWindows H p) (hg : ∀ x, 0≤g x)
    (h : ExtendedDensity μ (fun S => below (H.mass S)) g) :
    HasCoherentWindowDensity μ (H.volume em w).windows g :=
  (H.volume em w).toWindows em hg ((supplied_density_iff H).mp h)


end PhiMeans.ChoiceFree.PHI1.Hausdorff
