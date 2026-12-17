module
public import PHI1Paper.UnrestrictedSymmetry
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



variable {ν ν' : Set X → Q → Prop} {g : X → C} {E : Set X} {l : C}

def IncreasingMass (ν : Set X → Q → Prop) :=
  ∀ A B, A ⊆ B → ∀ r, ν A r → ν B r

theorem outer_increasing (d : DistanceData C X) (n : ℕ) (c : C) :
    IncreasingMass (Lower d n c) := by
  rintro A B i r ⟨δ,b,p,t,no⟩
  refine ⟨δ,b,p,t,?_⟩
  rintro ⟨U,v,a,k,s,m,h⟩
  exact no ⟨U,v,a,fun x u => k x (i u),s,m,h⟩

section
variable [MeasurableSpace X] {μ : CutMeasure X}

theorem PieceSum.change (eq : ∀ S, MeasurableSet S → ν S=ν' S)
    (h : PieceSum ν g E l) : PieceSum ν' g E l := by
  induction h with
  | zero => exact .zero _
  | @add _ S _ _ _ e i t u b _ ih =>
    rw [eq S e] at t
    exact .add e i t u b ih

theorem ExtendedDensity.change (eq : ∀ S, MeasurableSet S → ν S=ν' S)
    (h : ExtendedDensity μ ν g) : ExtendedDensity μ ν' g := by
  intro E e
  rw [←h E e]
  apply Set.ext
  intro r
  constructor
  · rintro ⟨l,t,b⟩
    exact ⟨l,t.change (fun S a => (eq S a).symm),b⟩
  rintro ⟨l,t,b⟩
  exact ⟨l,t.change eq,b⟩

theorem supplied_density_iff {c : C} (H : Supplied d n c) :
    ExtendedDensity μ (fun S => below (H.mass S)) g ↔ ExtendedDensity μ (Lower d n c) g := by
  have eq (S : Set X) (m : MeasurableSet S) : below (H.mass S)=Lower d n c S :=
    funext fun r => propext (H.spec S m r)
  exact ⟨ExtendedDensity.change eq,ExtendedDensity.change (fun S m => (eq S m).symm)⟩

include em in
theorem PieceSum.no_mass (mono : IncreasingMass ν)
    (h : PieceSum ν g E l) (no : ¬∃ m, 0<m ∧ MassBound (ν E) m) : l≤0 := by
  induction h with
  | zero => exact le_rfl
  | @add E S a m l e i t u b _ ih =>
    have z : m=0 := by
      rcases em (m=0) with z|z
      · exact z
      exact (no ⟨m,lt_of_le_of_ne t.1 (Ne.symm z),t.1,fun r h => mono S E i r (t.2 r h)⟩).elim
    rw [z,mul_zero,_root_.zero_add]
    apply ih
    rintro ⟨m,p,k⟩
    exact no ⟨m,p,k.1,fun r h => mono _ E (fun _ q => q.1) r (k.2 r h)⟩

include em in
theorem positive_from_support (mono : IncreasingMass ν)
    (h : ExtendedDensity μ ν g) (borel : CutBorelMeasurable d)
    (x : X) (sx : x∈cutMeasureSupport d μ)
    (T : X ≃ X) (iso : ∀ x y, d.dist (T x) (T y)=d.dist x y) (tx : T x=p)
    (cov : ∀ E, MeasurableSet E → ν (T ⁻¹' E)=ν E) : PositiveAt d ν p := by
  intro E o ep
  have op : IsCutOpenIn d univ (T ⁻¹' E) := by
    intro w _ g
    obtain ⟨r,t,l⟩ := o (T w) trivial g
    exact ⟨r,t,fun y _ k => l (T y) trivial ((iso w y).trans_le k)⟩
  have e := borel _ op
  rw [←cov E (borel _ o)]
  rcases em (∃ m, 0<m ∧ MassBound (ν (T ⁻¹' E)) m) with r|r
  · exact r
  have z := BracketedReal.le_antisymm (h.le e (fun _ a => a.no_mass em mono r))
    (μ.nonnegative _ e)
  exact (sx ⟨_,e,op,z,show T x∈E from tx.symm ▸ ep⟩).elim
end

include em in
theorem proper_reference (d : DistanceData C X) (p : X) (proper : BallCompact d) :
    letI : MeasurableSpace X := cutBorelSpace d
    ∀ (μ : CutMeasure X) (ν : Set X → Q → Prop) (ρ φ : C → C),
    HasPositiveLowerBound μ.total → IncreasingMass ν →
    (∀ t, 0≤t → 0≤ρ t) → (∀ t, 0≤t → 0≤φ t) →
    StrictAntiOn ρ (range (d.dist p)) → StrictMonoOn φ (Ici 0) →
    ExtendedDensity μ ν (fun x => ρ (d.dist p x)) →
    (∀ y, y≠p → ∃ R : CutMetricSwap d p y,
      ∀ E, MeasurableSet E → ν (R.equiv ⁻¹' E)=ν E) →
    (∀ y, HasFiniteValue μ (fun x => φ (d.dist y x))) →
    radialMinimizers μ d φ = {p} := by
  letI : MeasurableSpace X := cutBorelSpace d
  intro μ ν ρ φ mass mono hr hf dec inc law swap fin
  have borel := cutBorelSpace_open_measurable d
  have compact : ∀ k, HasFiniteCutOpenSubcovers.{0,0} d (cutIntegerClosedBall d p k) :=
    fun k => proper p _ (ofBase_le_iff.mpr (by rw [Nat.cast_succ];exact add_nonneg (constructiveRational_natCast_nonnegative _) ConstructiveRational.zero_lt_fraction_one.le))
  refine unrestricted_symmetry em d p μ ν ρ φ hr hf dec inc law ?_ swap fin
  obtain ⟨w,hw⟩ := cutMeasureSupport_nonempty_of_proper d μ em borel p compact mass
  rcases em (w=p) with e|e
  · exact positive_from_support em mono law borel w hw (Equiv.refl _)
      (fun _ _ => rfl) e (fun _ _ => rfl)
  obtain ⟨R,cov⟩ := swap w e
  exact positive_from_support em mono law borel w hw R.equiv R.isometry R.competitor cov

include em in
theorem outer_mean (z : X) (length : LengthConverse.Intrinsic d)
    (loc : ∀ x, LengthConverse.CompactAt d x) (opp : LocalOpposites d) (sy : LocalReflections d)
    (n : ℕ) (c : C) :
    letI : MeasurableSpace X := cutBorelSpace d
    ∀ (μ : CutMeasure X) (ρ φ : C → C),
    HasPositiveLowerBound μ.total →
    (∀ t, 0≤t → 0≤ρ t) → (∀ t, 0≤t → 0≤φ t) →
    StrictAntiOn ρ (range (d.dist z)) → StrictMonoOn φ (Ici 0) →
    ExtendedDensity μ (Lower d n c) (fun x => ρ (d.dist z x)) →
    (∀ y, HasFiniteValue μ (fun x => φ (d.dist y x))) →
    radialMinimizers μ d φ = {z} := by
  letI : MeasurableSpace X := cutBorelSpace d
  intro μ ρ φ mass hr hf dec inc law fin
  refine proper_reference em d z (reflections_proper em loc length opp sy) μ _
    ρ φ mass (outer_increasing d n c) hr hf dec inc law ?_ fin
  intro y ne
  obtain ⟨R⟩ := reflection_swaps em loc length opp sy ne
  exact ⟨R,fun E _ => funext fun r => propext (lower_preserved d n c R.equiv R.isometry E r)⟩


end PhiMeans.ChoiceFree.PHI1.Hausdorff
