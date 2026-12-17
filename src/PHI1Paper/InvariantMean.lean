module
public import PHI1Paper.GridTheorems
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


open SquareIndexing Lee.Constructive.CountableCoding
open PHI1Paper.CutUniqueValue
variable {q : X} {c s t L : C}

section
variable [MeasurableSpace X]

/-- Equality of scalar masses of bounded Borel sets under isometries.
There are no conditions on the integrals of translated functions. -/
def IsometryInvariant (d : DistanceData C X) (V : CutCoherentWindowMeasures X) :=
  ∀ (T : X ≃ X), (∀ x y, d.dist (T x) (T y)=d.dist x y) →
    ∀ K, ∀ h : K∈V.admitted, ∀ k : T ⁻¹' K∈V.admitted,
      (V.measure _ k).total=(V.measure _ h).total

theorem window_inter_total (V : CutCoherentWindowMeasures X) (K E : Set X)
    (k : K∈V.admitted) (e : MeasurableSet E) (i : E ∩ K∈V.admitted) :
    (V.measure _ i).total=(V.measure _ k).value E e := by
  have eq : univ ∩ (E ∩ K)=E ∩ K := Set.ext fun _ => ⟨And.right,fun h => ⟨trivial,h⟩⟩
  have g := V.coherent (E ∩ K) K i k (fun _ hx => hx.2) univ measurableSet_univ
    (eq.symm ▸ V.measurable _ i)
  have f := V.coherent K K k k (fun _ hx => hx) E e (V.measurable _ i)
  exact g.trans (((V.measure K k).value_congr eq _ _).trans f.symm)

include em in
theorem IsometryInvariant.covariant {V : CutCoherentWindowMeasures X}
    (eq : V.admitted=cutMetricWindowSets d p) (m : IsometryInvariant d V)
    (T : X ≃ X) (mt : Measurable T) (iso : ∀ x y, d.dist (T x) (T y)=d.dist x y) :
    V.Covariant T mt (V.metric_preimage_admitted d p eq T mt iso) := by
  intro K hK
  apply measure_ext
  intro E hE
  have i : E ∩ K∈V.admitted := by
    have mem : K∈cutMetricWindowSets d p := eq ▸ hK
    obtain ⟨mh,r,pr,g⟩ := mem
    rw [eq]
    exact ⟨inter_event em hE mh,r,pr,fun _ e => g _ e.2⟩
  have t := V.metric_preimage_admitted d p eq T mt iso
  have l := window_inter_total V _ _ (t K hK) (mt hE) (t _ i)
  exact l.symm.trans ((m T iso _ i (t _ i)).trans (window_inter_total V K E hK hE i))

theorem window_mass (V : CutCoherentWindowMeasures X) (K : Set X) (hK : K ∈ V.admitted) :
    (V.measure K hK).total =
      (V.measure K hK).value K (V.measurable K hK) := by
  have e : univ ∩ K=K := Set.ext fun _ => ⟨And.right,fun h => ⟨trivial,h⟩⟩
  have h := V.coherent K K hK hK (fun _ g => g) univ measurableSet_univ
    (e.symm ▸ V.measurable K hK)
  exact h.trans ((V.measure K hK).value_congr e _ _)

theorem invariant_ball_positive (em : ∀ P : Prop, P ∨ ¬ P) (V : CutCoherentWindowMeasures X)
    (ad : V.admitted=cutMetricWindowSets d p) (inv : IsometryInvariant d V)
    (μ : CutMeasure X) (borel : CutBorelMeasurable d)
    {ρ : C → C} (hρ : ∀ t, 0 ≤ t → 0 ≤ ρ t)
    (dec : StrictAntiOn ρ (metricDistanceInterval d))
    (law : HasCoherentWindowDensity μ V (fun x => ρ (d.dist p x)))
    {z : X} (supp : z ∈ cutMeasureSupport d μ)
    (T : X ≃ X) (iso : ∀ x y, d.dist (T x) (T y)=d.dist x y) (mt : Measurable T) (tz : T z=p)
    (r : Q) (hr : 0<r) (hK : {x | d.dist p x ≤ ofBase r} ∈ V.admitted) :
    HasPositiveLowerBound ((V.measure _ hK).value _ (V.measurable _ hK)) := by
  let K := {x | d.dist p x ≤ ofBase r}
  let E := T ⁻¹' K
  have hE : E ∈ V.admitted :=
    V.metric_preimage_admitted d p ad T mt iso K hK
  have sub : cutRationalOpenBall d z r ⊆ E := by
    intro x hx
    obtain ⟨s,hs,h⟩ := hx
    change d.dist p (T x) ≤ ofBase r
    rw [←tz,iso]
    exact h.trans (ofBase_le_iff.mpr hs.le)
  have stable {P : Prop} (h : ¬¬P) : P := (em P).elim id (fun hp => (h hp).elim)
  have mono := μ.value_le_of_subset (borel _ (isCutOpenIn_cutRationalOpenBall d univ z r))
    (V.measurable E hE) sub (fun x _ => em (x ∈ cutRationalOpenBall d z r))
    (fun _ => stable)
  obtain ⟨a,ha,m⟩ :=
    (mem_cutMeasureSupport_iff_openBall_mass_positive d μ em borel z).mp supp r hr
  have dom (x : X) : ρ (d.dist p x) ≤ ρ 0 :=
    strictAnti_distanceRange_antitone em d dec le_rfl (d.nonnegative p x) (withinDistanceRange_self d p x)
  let ν := V.measure E hE
  have bound : ∀ s : CutSimpleFunction X, Minorant (fun x => ρ (d.dist p x)) s →
      s.integral ν ≤ ρ 0 * ν.total := by
    intro s hs
    have q := CutSimpleFunction.integral_mono ν (s:=s) (t:=CutSimpleFunction.const (ρ 0))
      (fun x => (hs x).2.trans (dom x))
    rwa [CutSimpleFunction.integral_const] at q
  have f : HasFiniteValue ν (fun x => ρ (d.dist p x)) := ⟨_,bound⟩
  have nonneg (x : X) := hρ _ (d.nonnegative p x)
  have val := coherentWindowDensity_value em μ V law E hE nonneg f
  have le := (finiteValue_spec em ν nonneg f).2 _ bound
  rw [val] at le
  have massEq : ν.total = (V.measure K hK).total := inv T iso K hK hE
  rw [massEq,window_mass V] at le
  rcases em (HasPositiveLowerBound ((V.measure K hK).value K
      (V.measurable K hK))) with yes|no
  · exact yes
  have zero := BracketedReal.le_antisymm (cut_le_zero_of_not_hasPositiveLowerBound no)
    ((V.measure K hK).nonnegative _ _)
  rw [zero,mul_zero] at le
  exact (not_le_of_gt ha (ofBase_le_iff.mp ((ofBase_le_of_lower m).trans (mono.trans le)))).elim


end
include em in
theorem invariant_symm (z : X) (length : LengthConverse.Intrinsic d)
    (s : DifferentialSymmetry d n) :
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
  have proper := proper_of_atlas em (s.reflections em).atlas length
  have borel := cutBorelSpace_open_measurable d
  have compact : ∀ k, HasFiniteCutOpenSubcovers.{0,0} d (cutIntegerClosedBall d z k) :=
    fun k => proper z _ (ofBase_le_iff.mpr (by rw [Nat.cast_succ];exact add_nonneg (constructiveRational_natCast_nonnegative _) ConstructiveRational.zero_lt_fraction_one.le))
  apply symm_of_strictProfiles_cutBorelMetricSwaps em d z μ D ad ρ φ
    hr hf dec inc law ?_ ?_ fin
  · intro y ne
    obtain ⟨R⟩ := s.exchange em length z y ne
    exact ⟨R,IsometryInvariant.covariant em ad inv R.equiv R.borel_measurable.1 R.isometry⟩
  · obtain ⟨w,hw⟩ := cutMeasureSupport_nonempty_of_proper d μ em borel z compact mass
    rcases em (w=z) with e|e
    · exact invariant_ball_positive em D ad inv μ borel hr dec law hw (Equiv.refl _)
        (fun _ _ => rfl) (fun _ a => a) e
    · obtain ⟨R⟩ := s.exchange em length z w e
      exact invariant_ball_positive em D ad inv μ borel hr dec law hw R.equiv R.isometry
        R.borel_measurable.1 R.competitor


end PhiMeans.ChoiceFree.PHI1.Hausdorff
