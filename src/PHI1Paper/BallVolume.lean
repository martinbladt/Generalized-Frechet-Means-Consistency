module
public import PHI1Paper.HausdorffVolume

@[expose] public section
namespace PhiMeans.ChoiceFree.PHI1.Hausdorff
open PHI1ACFree.CompactAnalysis
open Set BracketedReal ExtendedCutIntegral
set_option autoImplicit false
local notation "C" => CutReal
local notation "Q" => ConstructiveRational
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
universe u
variable {X : Type u}

variable {d : DistanceData C X} {p : X} {n : ℕ} {c : C} [MeasurableSpace X]

theorem volume_mass (V : Volume d p n c) (K : Set X) (hK : K ∈ V.windows.admitted) :
    (V.windows.measure K hK).total =
      (V.windows.measure K hK).value K (V.windows.measurable K hK) := by
  have e : univ ∩ K=K := Set.ext fun _ => ⟨And.right,fun h => ⟨trivial,h⟩⟩
  have h := V.windows.coherent K K hK hK (fun _ g => g) univ measurableSet_univ
    (e.symm ▸ V.windows.measurable K hK)
  exact h.trans ((V.windows.measure K hK).value_congr e _ _)

theorem ball_positive (em : ∀ P : Prop, P ∨ ¬ P) (V : Volume d p n c)
    (μ : CutMeasure X) (borel : CutBorelMeasurable d)
    {ρ : C → C} (hρ : ∀ t, 0 ≤ t → 0 ≤ ρ t)
    (dec : StrictAntiOn ρ (metricDistanceInterval d))
    (law : HasCoherentWindowDensity μ V.windows (fun x => ρ (d.dist p x)))
    {z : X} (supp : z ∈ cutMeasureSupport d μ)
    (T : X ≃ X) (iso : ∀ x y, d.dist (T x) (T y)=d.dist x y) (mt : Measurable T) (tz : T z=p)
    (r : Q) (hr : 0<r) (hK : {x | d.dist p x ≤ ofBase r} ∈ V.windows.admitted) :
    HasPositiveLowerBound ((V.windows.measure _ hK).value _ (V.windows.measurable _ hK)) := by
  let K := {x | d.dist p x ≤ ofBase r}
  let E := T ⁻¹' K
  have hE : E ∈ V.windows.admitted :=
    V.windows.metric_preimage_admitted d p rfl T mt iso K hK
  have sub : cutRationalOpenBall d z r ⊆ E := by
    intro x hx
    obtain ⟨s,hs,h⟩ := hx
    change d.dist p (T x) ≤ ofBase r
    rw [←tz,iso]
    exact h.trans (ofBase_le_iff.mpr hs.le)
  have stable {P : Prop} (h : ¬¬P) : P := (em P).elim id (fun hp => (h hp).elim)
  have mono := μ.value_le_of_subset (borel _ (isCutOpenIn_cutRationalOpenBall d univ z r))
    (V.windows.measurable E hE) sub (fun x _ => em (x ∈ cutRationalOpenBall d z r))
    (fun _ => stable)
  obtain ⟨a,ha,m⟩ :=
    (mem_cutMeasureSupport_iff_openBall_mass_positive d μ em borel z).mp supp r hr
  have dom (x : X) : ρ (d.dist p x) ≤ ρ 0 :=
    strictAnti_distanceRange_antitone em d dec le_rfl (d.nonnegative p x) (withinDistanceRange_self d p x)
  let ν := V.windows.measure E hE
  have bound : ∀ s : CutSimpleFunction X, Minorant (fun x => ρ (d.dist p x)) s →
      s.integral ν ≤ ρ 0 * ν.total := by
    intro s hs
    have q := CutSimpleFunction.integral_mono ν (s:=s) (t:=CutSimpleFunction.const (ρ 0))
      (fun x => (hs x).2.trans (dom x))
    rwa [CutSimpleFunction.integral_const] at q
  have f : HasFiniteValue ν (fun x => ρ (d.dist p x)) := ⟨_,bound⟩
  have nonneg (x : X) := hρ _ (d.nonnegative p x)
  have val := coherentWindowDensity_value em μ V.windows law E hE nonneg f
  have le := (finiteValue_spec em ν nonneg f).2 _ bound
  rw [val] at le
  have massEq : ν.total = (V.windows.measure K hK).total :=
    by
      have hh := congrArg FiniteOrderedMeasure.total (V.covariant T mt iso K hK)
      exact hh
  rw [massEq,volume_mass V] at le
  rcases em (HasPositiveLowerBound ((V.windows.measure K hK).value K
      (V.windows.measurable K hK))) with yes|no
  · exact yes
  have zero := BracketedReal.le_antisymm (cut_le_zero_of_not_hasPositiveLowerBound no)
    ((V.windows.measure K hK).nonnegative _ _)
  rw [zero,mul_zero] at le
  exact (not_le_of_gt ha (ofBase_le_iff.mp ((ofBase_le_of_lower m).trans (mono.trans le)))).elim

end PhiMeans.ChoiceFree.PHI1.Hausdorff
