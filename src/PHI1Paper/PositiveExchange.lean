module
public import PHI1Paper.PositiveMesh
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




namespace Mass
variable {c : C} {wgt : X → C}

include em in
theorem full (p : X) (move : ∀ x, ∃ T : X ≃ X,
    (∀ y z, d.dist (T y) (T z)=d.dist y z) ∧ T x=p) :
    letI : MeasurableSpace X := cutBorelSpace d
    ∀ μ : CutMeasure X, ExtendedDensity μ (Lower d n c) wgt →
    HasPositiveLowerBound μ.total → PositiveAt d (Lower d n c) p := by
  letI : MeasurableSpace X := cutBorelSpace d
  intro μ law mass E op h
  obtain ⟨r,pr,l⟩ := op p trivial h
  obtain ⟨s,ps,f⟩ := UniformSimpleApproximation.exists_rational_half pr
  obtain ⟨S,m,x,b,g⟩ := positive_patch em (cutBorelSpace_open_measurable d) law mass ps
  obtain ⟨T,iso,t⟩ := move x
  have sub : S ⊆ T ⁻¹' E := by
    intro y v
    apply l (T y) trivial
    rw [←t,iso,←f,ofBase_add]
    exact b y v
  have u : ∃ a, 0<a ∧ MassBound (Lower d n c S) a := by
    rcases em (∃ a, 0<a ∧ MassBound (Lower d n c S) a) with e|e
    · exact e
    exact (g (BracketedReal.le_antisymm (law.le m (fun _ q => q.no_mass em (outer_increasing d n c) e))
      (μ.nonnegative _ _))).elim
  obtain ⟨a,pa,na,ma⟩ := u
  exact ⟨a,pa,na,fun q v => (lower_preserved d n c T iso E q).mp
    (outer_increasing d n c _ _ sub q (ma q v))⟩

include em in
/-- Hausdorff geometry and point exchange suffice. Completeness, a
countable basis and compact metric balls are all unnecessary here. -/
theorem center (p : X) (swap : ∀ y, y≠p → Nonempty (CutMetricSwap d p y))
    (n : ℕ) (c : C) : CenterConclusion d p n c := by
  letI : MeasurableSpace X := cutBorelSpace d
  intro μ ρ φ mass hr hf dec inc law fin
  refine unrestricted_symmetry em d p μ _ ρ φ hr hf dec inc law (full em p ?_ μ law mass) ?_ fin
  · intro x
    rcases em (x=p) with rfl|ne
    · exact ⟨Equiv.refl _,fun _ _ => rfl,rfl⟩
    obtain ⟨R⟩ := swap x ne
    exact ⟨R.equiv,R.isometry,R.competitor⟩
  intro y ne
  obtain ⟨R⟩ := swap y ne
  exact ⟨R,fun E _ => funext fun r => propext (lower_preserved d n c R.equiv R.isometry E r)⟩

include em in
theorem symm (p : X) (swap : ∀ y, y≠p → Nonempty (CutMetricSwap d p y)) :
    letI : MeasurableSpace X := cutBorelSpace d
    ∀ (H : Supplied d n c) (μ : CutMeasure X) (ρ φ : C → C),
    HasPositiveLowerBound μ.total →
    (∀ t, 0≤t → 0≤ρ t) → (∀ t, 0≤t → 0≤φ t) →
    StrictAntiOn ρ (range (d.dist p)) → StrictMonoOn φ (Ici 0) →
    ExtendedDensity μ (fun S => below (H.mass S)) (fun x => ρ (d.dist p x)) →
    (∀ y, HasFiniteValue μ (fun x => φ (d.dist y x))) →
    radialMinimizers μ d φ = {p} :=
  (center em p swap n c).supplied

end Mass
end PhiMeans.ChoiceFree.PHI1.Hausdorff
