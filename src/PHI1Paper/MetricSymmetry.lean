module

public import PHI1Paper.WindowDensity
public import PHI1Paper.BorelDistanceTools

@[expose] public section

/-! # Metric symmetry with general exchanges and the actual distance range

The density is compared only on nonnegative radii bounded by an actual
pairwise distance. An exchange is an explicit equivalence interchanging
the two centers; its square need not be the identity. All conclusions use
the actual lower integral of the supplied countably additive measure.
-/
namespace PhiMeans.ChoiceFree.PHI1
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
variable {X : Type*}

/-- An explicit isometric bijection exchanging two supplied centers.
No inverse is selected from a proof of bijectivity. -/
structure CutMetricSwap (d : DistanceData C X) (p y : X) where
  equiv : X ≃ X
  isometry : ∀ a b, d.dist (equiv a) (equiv b) = d.dist a b
  center : equiv p = y
  competitor : equiv y = p

namespace CutMetricSwap
variable {d : DistanceData C X} {p y : X} (R : CutMetricSwap d p y)

theorem radius_center (x : X) : d.dist (R.equiv x) p = d.dist x y := by
  exact (congrArg (d.dist (R.equiv x)) R.competitor.symm).trans (R.isometry x y)

theorem radius_competitor (x : X) : d.dist (R.equiv x) y = d.dist x p := by
  exact (congrArg (d.dist (R.equiv x)) R.center.symm).trans (R.isometry x p)

/-- An old involutive exchange supplies the new, weaker interface. -/
def ofExchange (R : CutMetricExchange d p y) : CutMetricSwap d p y where
  equiv := R.equiv
  isometry := R.isometry
  center := R.center
  competitor := R.competitor

end CutMetricSwap

/-- A radius lies below some actual distance. No diameter or extremizer
is selected, and boundedness of the entire space is not required. -/
def WithinDistanceRange (d : DistanceData C X) (t : C) : Prop :=
  ∃ a b : X, t ≤ d.dist a b

theorem withinDistanceRange_self (d : DistanceData C X) (a b : X) :
    WithinDistanceRange d (d.dist a b) := ⟨a,b,le_rfl⟩

theorem WithinDistanceRange.mono {d : DistanceData C X} {a b : C}
    (hb : WithinDistanceRange d b) (hab : a ≤ b) : WithinDistanceRange d a := by
  obtain ⟨x,y,h⟩ := hb
  exact ⟨x,y,hab.trans h⟩

/-- The nonnegative interval exhausted by actual pairwise distances. -/
def metricDistanceInterval (d : DistanceData C X) : Set C :=
  {t | 0 ≤ t ∧ WithinDistanceRange d t}

/-- Explicit EM turns strict decrease into weak decrease on this interval. -/
theorem strictAnti_distanceRange_antitone (em : ∀ P : Prop, P ∨ ¬ P)
    (d : DistanceData C X) {ρ : C → C}
    (hρ : StrictAntiOn ρ (metricDistanceInterval d))
    {a b : C} (ha : 0 ≤ a) (hab : a ≤ b) (hb : WithinDistanceRange d b) :
    ρ b ≤ ρ a := by
  rcases em (a=b) with he | hn
  · rw [he]
  · exact (hρ ⟨ha,hb.mono hab⟩ ⟨ha.trans hab,hb⟩ (lt_of_le_of_ne hab hn)).le

/-- Strict decrease supplies the positive rational gaps used by the local ball. -/
theorem strictAnti_distanceRange_gap (em : ∀ P : Prop, P ∨ ¬ P)
    (d : DistanceData C X) {ρ : C → C}
    (hρ : StrictAntiOn ρ (metricDistanceInterval d))
    {a b : Q} (ha : 0 ≤ a) (hab : a < b) (hb : WithinDistanceRange d (ofBase b)) :
    HasPositiveLowerBound (ρ (ofBase a)-ρ (ofBase b)) := by
  have hqa : (0 : C) ≤ ofBase a := ofBase_le_iff.mpr ha
  have hle : (ofBase a : C) ≤ ofBase b := ofBase_le_iff.mpr hab.le
  have hlt : (ofBase a : C) < ofBase b :=
    lt_of_le_of_ne hle (fun he => hab.ne (ofBase_injective he))
  have hg := hρ ⟨hqa,hb.mono hle⟩ ⟨hqa.trans hle,hb⟩ hlt
  exact hasPositiveLowerBound_of_nonzero_of_em em (sub_nonneg.mpr hg.le)
    (fun hz => hg.ne (sub_eq_zero.mp hz).symm)

private theorem strictMono_nonnegative_monotone (em : ∀ P : Prop, P ∨ ¬ P)
    {φ : C → C} (hφ : StrictMonoOn φ (Ici 0))
    {a b : C} (ha : 0 ≤ a) (hab : a ≤ b) : φ a ≤ φ b := by
  rcases em (a=b) with he | hn
  · rw [he]
  · exact (hφ ha (ha.trans hab) (lt_of_le_of_ne hab hn)).le

private theorem strictMono_nonnegative_gap (em : ∀ P : Prop, P ∨ ¬ P)
    {φ : C → C} (hφ : StrictMonoOn φ (Ici 0))
    {a b : Q} (ha : 0 ≤ a) (hab : a < b) :
    HasPositiveLowerBound (φ (ofBase b)-φ (ofBase a)) := by
  have hqa : (0 : C) ≤ ofBase a := ofBase_le_iff.mpr ha
  have hle : (ofBase a : C) ≤ ofBase b := ofBase_le_iff.mpr hab.le
  have hlt : (ofBase a : C) < ofBase b :=
    lt_of_le_of_ne hle (fun he => hab.ne (ofBase_injective he))
  have hg := hφ hqa (hqa.trans hle) hlt
  exact hasPositiveLowerBound_of_nonzero_of_em em (sub_nonneg.mpr hg.le)
    (fun hz => hg.ne (sub_eq_zero.mp hz).symm)

variable [MeasurableSpace X]

private theorem bounded_hasFiniteValue (νE : CutMeasure X) {f : X → C} {B : C}
    (hB : ∀ x, f x ≤ B) : HasFiniteValue νE f := by
  refine ⟨B*νE.total,fun s hs => ?_⟩
  have H := CutSimpleFunction.integral_mono νE (t := CutSimpleFunction.const B)
    (fun x => (hs x).2.trans (hB x))
  rwa [CutSimpleFunction.integral_const] at H

/-- The geometric comparison region and the positive mass gap needed for
an exchange proof. These are stated for the actual probability measure. -/
def MetricSwapEventGap (μ : CutMeasure X) (d : DistanceData C X) (φ : C → C)
    (p y : X) : Prop :=
  ∃ R : CutMetricSwap d p y, ∃ hT : Measurable R.equiv,
    Measurable R.equiv.symm ∧
    let S : Set X := {x | d.dist p x ≤ d.dist y x}
    EventDominatesOn μ (μ.map R.equiv hT) S ∧
      ∃ (E : Set X) (hE : MeasurableSet E) (c : C), E ⊆ S ∧
        HasPositiveLowerBound c ∧
        HasPositiveLowerBound (μ.value E hE-(μ.map R.equiv hT).value E hE) ∧
        ∀ x ∈ E, c ≤ posPart (φ (d.dist y x)-φ (d.dist p x))

private theorem swap_pos_not_le_zero {a : C} (ha : HasPositiveLowerBound a) : ¬ a ≤ 0 := by
  obtain ⟨η,hη,hl⟩ := ha
  exact fun h => (not_le_of_gt hη) (ofBase_le_iff.mp ((ofBase_le_of_lower hl).trans h))

/-- Once event domination and the strict local gap have been supplied,
the entire actual radial mean set is the singleton p. The loss is only
nonnegative and nondecreasing. This is the analytic reduction of symm,
not the as-yet-unproved unrestricted Riemannian density theorem. -/
theorem symm_of_metricSwapEventGap (em : ∀ P : Prop, P ∨ ¬ P)
    (μ : CutMeasure X) (d : DistanceData C X) (hBorel : CutBorelMeasurable d)
    (φ : C → C) (hφ : ∀ t, 0 ≤ t → 0 ≤ φ t)
    (hMono : ∀ a b, 0 ≤ a → a ≤ b → φ a ≤ φ b)
    (hF : ∀ y, HasFiniteValue μ (fun x => φ (d.dist y x))) (p : X)
    (hEx : ∀ y, y ≠ p → MetricSwapEventGap μ d φ p y) :
    radialMinimizers μ d φ = {p} := by
  let V (y : X) := finiteValue em μ (fun x => φ (d.dist y x))
    (fun x => hφ _ (d.nonnegative y x)) (hF y)
  have hVal (y : X) : radialObjective μ d φ y = {r : Q | (V y).lower r} :=
    finiteValue_lower em μ (fun x => hφ _ (d.nonnegative y x)) (hF y)
  have hStrict (y : X) (hy : y ≠ p) : HasPositiveLowerBound (V y-V p) := by
    obtain ⟨R,hT,hi,hDom,E,hE,c,hES,hc,hMass,hCore⟩ := hEx y hy
    have hA (x : X) : φ (d.dist p (R.equiv x)) = φ (d.dist y x) := by
      rw [d.symmetric p (R.equiv x),R.radius_center,d.symmetric x y]
    have hB (x : X) : φ (d.dist y (R.equiv x)) = φ (d.dist p x) := by
      rw [d.symmetric y (R.equiv x),R.radius_competitor,d.symmetric x p]
    have hZero (x : X) (hx : x ∉ {x | d.dist p x ≤ d.dist y x}) :
        φ (d.dist y x) ≤ φ (d.dist p x) :=
      hMono _ _ (d.nonnegative y x) (FiniteMeasurablePartition.cut_le_of_not_ge hx)
    have H := finiteValue_exchange_gap em μ R.equiv hT hi
      (fun x => hφ _ (d.nonnegative p x)) (fun x => hφ _ (d.nonnegative y x))
      (measurableCutLowerRays_radial_monotone_nonnegative_ray em d hBorel p φ hMono)
      (measurableCutLowerRays_radial_monotone_nonnegative_ray em d hBorel y φ hMono)
      (hF p) (hF y) hA hB _ E hE hES hDom hZero hc.nonneg hCore
    have H' : c*(μ.value E hE-(μ.map R.equiv hT).value E hE) ≤ V y-V p := by
      apply le_sub_iff_add_le.mpr
      change c*(μ.value E hE-(μ.map R.equiv hT).value E hE)+V p ≤ V y
      rw [_root_.add_comm]
      exact H
    exact (hasPositiveLowerBound_mul hc hMass).mono H'
  have hMin (y : X) : V p ≤ V y := by
    rcases em (y = p) with he | hn
    · rw [he]
    · exact sub_nonneg.mp (hStrict y hn).nonneg
  apply Set.ext
  intro x
  constructor
  · intro hx
    rcases em (x=p) with he | hn
    · exact he
    · have h := hx p
      rw [hVal x,hVal p] at h
      exact (swap_pos_not_le_zero (hStrict x hn) (sub_nonpos.mpr h)).elim
  · intro hx
    have he : x=p := hx
    subst x
    intro y
    rw [hVal p,hVal y]
    exact hMin y

/-- Event domination is derived from the radial density equation and
covariance of finite volume restrictions. No global finite volume occurs. -/
theorem metricSwapDensity_eventDominates (em : ∀ P : Prop, P ∨ ¬ P)
    (μ : CutMeasure X) (M : CutCoherentWindowMeasures X)
    (d : DistanceData C X) (p y : X) (hBorel : CutBorelMeasurable d)
    (hAdmitted : M.admitted = cutMetricWindowSets d p)
    (ρ : C → C) (hρ : ∀ t, 0 ≤ t → 0 ≤ ρ t)
    (hAnti : ∀ a b, 0 ≤ a → a ≤ b → WithinDistanceRange d b → ρ b ≤ ρ a)
    (hLaw : HasCoherentWindowDensity μ M (fun x => ρ (d.dist p x)))
    (R : CutMetricSwap d p y) (hT : Measurable R.equiv) (hi : Measurable R.equiv.symm)
    (hCov : M.Covariant R.equiv hT
      (M.metric_preimage_admitted d p hAdmitted R.equiv hT R.isometry)) :
    EventDominatesOn μ (μ.map R.equiv hT) {x | d.dist p x ≤ d.dist y x} := by
  apply eventDominatesOn_of_metricWindows em μ (μ.map R.equiv hT) d p hBorel
  intro E hE hES
  have hEM : E ∈ M.admitted := hAdmitted.symm ▸ hE
  let νE := M.measure E hEM
  have hf (x : X) : 0 ≤ ρ (d.dist p x) := hρ _ (d.nonnegative p x)
  have hg (x : X) : 0 ≤ ρ (d.dist y x) := hρ _ (d.nonnegative y x)
  have hF : HasFiniteValue νE (fun x => ρ (d.dist p x)) :=
    bounded_hasFiniteValue νE (fun x => hAnti 0 _ le_rfl (d.nonnegative p x) (withinDistanceRange_self d p x))
  have hG : HasFiniteValue νE (fun x => ρ (d.dist y x)) :=
    bounded_hasFiniteValue νE (fun x => hAnti 0 _ le_rfl (d.nonnegative y x) (withinDistanceRange_self d y x))
  have hV := coherentWindowDensity_value em μ M hLaw E hEM hf hF
  have hW := coherentWindowDensity_map_value em μ M hLaw R.equiv hT hi E hEM
    (M.metric_preimage_admitted d p hAdmitted R.equiv hT R.isometry E hEM)
    (hCov E hEM) (fun x => by
      rw [d.symmetric y (R.equiv x),R.radius_competitor,d.symmetric x p]) hg hG
  rw [← hV,← hW]
  have H := support_finiteValue_le_add em νE (M.measurable E hEM)
    (coherentWindow_compl_null em M E hEM) hg hf hG hF (e := 0) le_rfl
    (fun x hx => (hAnti _ _ (d.nonnegative p x) (hES hx) (withinDistanceRange_self d y x)).trans_eq (_root_.add_zero _).symm)
  simpa only [zero_mul,_root_.add_zero] using H


/-- A local lower density bound and an upper bound for the exchanged
density give a quantitative gap between actual event masses. -/
theorem metricSwapDensity_mass_gap (em : ∀ P : Prop, P ∨ ¬ P)
    (μ : CutMeasure X) (M : CutCoherentWindowMeasures X)
    (d : DistanceData C X) (p y : X)
    (hAdmitted : M.admitted = cutMetricWindowSets d p)
    (ρ : C → C) (hρ : ∀ t, 0 ≤ t → 0 ≤ ρ t)
    (hAnti : ∀ a b, 0 ≤ a → a ≤ b → WithinDistanceRange d b → ρ b ≤ ρ a)
    (hLaw : HasCoherentWindowDensity μ M (fun x => ρ (d.dist p x)))
    (R : CutMetricSwap d p y) (hT : Measurable R.equiv) (hi : Measurable R.equiv.symm)
    (hCov : M.Covariant R.equiv hT
      (M.metric_preimage_admitted d p hAdmitted R.equiv hT R.isometry))
    (E : Set X) (hE : E ∈ M.admitted) (a b : C) (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hRangeA : WithinDistanceRange d a)
    (hNear : ∀ x ∈ E, d.dist p x ≤ a) (hFar : ∀ x ∈ E, b ≤ d.dist y x) :
    (ρ a-ρ b)*(M.measure E hE).value E (M.measurable E hE) ≤
      μ.value E (M.measurable E hE)-(μ.map R.equiv hT).value E (M.measurable E hE) := by
  let νE := M.measure E hE
  have hf (x : X) : 0 ≤ ρ (d.dist p x) := hρ _ (d.nonnegative p x)
  have hg (x : X) : 0 ≤ ρ (d.dist y x) := hρ _ (d.nonnegative y x)
  have hF : HasFiniteValue νE (fun x => ρ (d.dist p x)) :=
    bounded_hasFiniteValue νE (fun x => hAnti 0 _ le_rfl (d.nonnegative p x) (withinDistanceRange_self d p x))
  have hG : HasFiniteValue νE (fun x => ρ (d.dist y x)) :=
    bounded_hasFiniteValue νE (fun x => hAnti 0 _ le_rfl (d.nonnegative y x) (withinDistanceRange_self d y x))
  have hV := coherentWindowDensity_value em μ M hLaw E hE hf hF
  have hW := coherentWindowDensity_map_value em μ M hLaw R.equiv hT hi E hE
    (M.metric_preimage_admitted d p hAdmitted R.equiv hT R.isometry E hE)
    (hCov E hE) (fun x => by
      rw [d.symmetric y (R.equiv x),R.radius_competitor,d.symmetric x p]) hg hG
  have hLo := finiteValue_ge_mul_mass em νE hf hF E (M.measurable E hE) (hρ a ha)
    (fun x hx => hAnti _ _ (d.nonnegative p x) (hNear x hx) hRangeA)
  have hHi := support_finiteValue_le_const em νE (M.measurable E hE)
    (coherentWindow_compl_null em M E hE) hg hG (hρ b hb)
    (fun x hx => hAnti _ _ hb (hFar x hx) (withinDistanceRange_self d y x))
  have hTotal : νE.total = νE.value E (M.measurable E hE) := by
    have H := νE.value_compl_eq_sub (M.measurable E hE) (fun x => em (x ∈ E))
    rw [coherentWindow_compl_null em M E hE] at H
    exact sub_eq_zero.mp H.symm
  rw [hTotal] at hHi
  have H := sub_le_sub hLo hHi
  rw [hV,hW] at H
  exact (show (ρ a-ρ b)*νE.value E (M.measurable E hE) =
    ρ a*νE.value E (M.measurable E hE)-ρ b*νE.value E (M.measurable E hE) by ring).trans_le H

/-- The event-gap hypothesis is now derived from the actual radial density
law, covariance of finite restrictions, and positive local volume. -/
theorem metricSwapDensity_eventGap (em : ∀ P : Prop, P ∨ ¬ P)
    (μ : CutMeasure X) (M : CutCoherentWindowMeasures X)
    (d : DistanceData C X) (p y : X) (hy : y ≠ p) (hBorel : CutBorelMeasurable d)
    (hAdmitted : M.admitted = cutMetricWindowSets d p)
    (ρ φ : C → C) (hρ : ∀ t, 0 ≤ t → 0 ≤ ρ t)
    (hAnti : ∀ a b, 0 ≤ a → a ≤ b → WithinDistanceRange d b → ρ b ≤ ρ a)
    (hMono : ∀ a b, 0 ≤ a → a ≤ b → φ a ≤ φ b)
    (hρGap : ∀ {a b : Q}, 0 ≤ a → a < b → ofBase b ≤ d.dist p y →
      HasPositiveLowerBound (ρ (ofBase a)-ρ (ofBase b)))
    (hφGap : ∀ {a b : Q}, 0 ≤ a → a < b → ofBase b ≤ d.dist p y →
      HasPositiveLowerBound (φ (ofBase b)-φ (ofBase a)))
    (hLaw : HasCoherentWindowDensity μ M (fun x => ρ (d.dist p x)))
    (R : CutMetricSwap d p y) (hT : Measurable R.equiv) (hi : Measurable R.equiv.symm)
    (hCov : M.Covariant R.equiv hT
      (M.metric_preimage_admitted d p hAdmitted R.equiv hT R.isometry))
    (hMass : ∀ r : Q, 0 < r → ∀ hE : {x | d.dist p x ≤ ofBase r} ∈ M.admitted,
      HasPositiveLowerBound ((M.measure _ hE).value _ (M.measurable _ hE))) :
    MetricSwapEventGap μ d φ p y := by
  have hSep := hasPositiveLowerBound_of_nonzero_of_em em (d.nonnegative p y)
    (fun hz => hy ((d.eq_zero_iff p y).mp hz).symm)
  obtain ⟨η,hη,hSep⟩ := hSep
  obtain ⟨r,hr,hSmall⟩ := UniformSimpleApproximation.exists_scalar_mul_tolerance (3 : C) hη
  have hr0 : (0 : C) ≤ ofBase r := ofBase_le_iff.mpr hr.le
  have hRoom : (ofBase (r+r) : C)+ofBase r ≤ d.dist p y := calc
    _ = (3 : C)*ofBase r := by rw [ofBase_add]; ring
    _ ≤ cutAbs (3 : C)*ofBase r := cut_mul_le_mul_right (le_cutAbs _) hr0
    _ ≤ ofBase η := hSmall
    _ ≤ d.dist p y := ofBase_le_of_lower hSep
  have hRad : r < r+r := lt_add_of_pos_right r hr
  have hb : (ofBase (r+r) : C) ≤ d.dist p y := (le_add_of_nonneg_right hr0).trans hRoom
  let E : Set X := {x | d.dist p x ≤ ofBase r}
  have hE : MeasurableSet E := measurableSet_cutClosedBall_of_borel d em hBorel p r
  have hEM : E ∈ M.admitted := by
    rw [hAdmitted]
    exact ⟨hE,ofBase r,hr0,fun x hx => (d.symmetric x p).trans_le hx⟩
  have hFar (x : X) (hx : x ∈ E) : (ofBase (r+r) : C) ≤ d.dist y x := by
    have H := hRoom.trans ((d.triangle p x y).trans
      (BracketedReal.add_le_add hx (le_rfl : d.dist x y ≤ d.dist x y)))
    have hs := sub_le_sub_right H (ofBase r)
    have ht : (ofBase (r+r) : C) ≤ d.dist x y := by
      simpa only [add_sub_cancel_right,add_sub_cancel_left] using hs
    exact ht.trans_eq (d.symmetric x y)
  let c := φ (ofBase (r+r))-φ (ofBase r)
  have hc : HasPositiveLowerBound c := hφGap hr.le hRad hb
  have hD : HasPositiveLowerBound (ρ (ofBase r)-ρ (ofBase (r+r))) := hρGap hr.le hRad hb
  have hM := metricSwapDensity_mass_gap em μ M d p y hAdmitted ρ hρ hAnti hLaw R hT hi hCov
    E hEM (ofBase r) (ofBase (r+r)) hr0 (ofBase_le_iff.mpr (le_trans hr.le hRad.le))
    ⟨p,y,(ofBase_le_iff.mpr hRad.le).trans hb⟩ (fun _ hx => hx) hFar
  refine ⟨R,hT,hi,metricSwapDensity_eventDominates em μ M d p y hBorel hAdmitted ρ hρ hAnti hLaw R hT hi hCov,
    E,hE,c,?_,hc,(hasPositiveLowerBound_mul hD (hMass r hr hEM)).mono hM,?_⟩
  · intro x hx
    exact hx.trans ((ofBase_le_iff.mpr hRad.le).trans (hFar x hx))
  · intro x hx
    exact (sub_le_sub
      (hMono _ _ (ofBase_le_iff.mpr (le_trans hr.le hRad.le)) (hFar x hx))
      (hMono _ _ (d.nonnegative p x) hx)).trans (le_posPart _)

/-- A positive, explicit local contribution to the objective gap. The radius
is obtained existentially from separation; no sequence or radius selector is used. -/
theorem metricSwapDensity_quantitativeGap (em : ∀ P : Prop, P ∨ ¬ P)
    (μ : CutMeasure X) (M : CutCoherentWindowMeasures X)
    (d : DistanceData C X) (p y : X) (hy : y ≠ p) (hBorel : CutBorelMeasurable d)
    (hAdmitted : M.admitted = cutMetricWindowSets d p)
    (ρ φ : C → C) (hρ : ∀ t, 0 ≤ t → 0 ≤ ρ t)
    (hφ : ∀ t, 0 ≤ t → 0 ≤ φ t)
    (hAnti : ∀ a b, 0 ≤ a → a ≤ b → WithinDistanceRange d b → ρ b ≤ ρ a)
    (hMono : ∀ a b, 0 ≤ a → a ≤ b → φ a ≤ φ b)
    (hρGap : ∀ {a b : Q}, 0 ≤ a → a < b → ofBase b ≤ d.dist p y →
      HasPositiveLowerBound (ρ (ofBase a)-ρ (ofBase b)))
    (hφGap : ∀ {a b : Q}, 0 ≤ a → a < b → ofBase b ≤ d.dist p y →
      HasPositiveLowerBound (φ (ofBase b)-φ (ofBase a)))
    (hLaw : HasCoherentWindowDensity μ M (fun x => ρ (d.dist p x)))
    (R : CutMetricSwap d p y) (hT : Measurable R.equiv) (hi : Measurable R.equiv.symm)
    (hCov : M.Covariant R.equiv hT
      (M.metric_preimage_admitted d p hAdmitted R.equiv hT R.isometry))
    (hMass : ∀ r : Q, 0 < r → ∀ hE : {x | d.dist p x ≤ ofBase r} ∈ M.admitted,
      HasPositiveLowerBound ((M.measure _ hE).value _ (M.measurable _ hE))) :
    ∀ (hFp : HasFiniteValue μ (fun x => φ (d.dist p x)))
      (hFy : HasFiniteValue μ (fun x => φ (d.dist y x))),
    ∃ r : Q, 0 < r ∧ (ofBase (r+r+r) : C) ≤ d.dist p y ∧
      ∃ hE : {x | d.dist p x ≤ ofBase r} ∈ M.admitted,
      HasPositiveLowerBound ((φ (ofBase (r+r))-φ (ofBase r)) *
        ((ρ (ofBase r)-ρ (ofBase (r+r))) *
          (M.measure _ hE).value _ (M.measurable _ hE))) ∧
      (φ (ofBase (r+r))-φ (ofBase r)) *
        ((ρ (ofBase r)-ρ (ofBase (r+r))) *
          (M.measure _ hE).value _ (M.measurable _ hE)) ≤
      finiteValue em μ (fun x => φ (d.dist y x)) (fun x => hφ _ (d.nonnegative y x)) hFy -
        finiteValue em μ (fun x => φ (d.dist p x)) (fun x => hφ _ (d.nonnegative p x)) hFp := by
  intro hFp hFy
  have hSep := hasPositiveLowerBound_of_nonzero_of_em em (d.nonnegative p y)
    (fun hz => hy ((d.eq_zero_iff p y).mp hz).symm)
  obtain ⟨η,hη,hSep⟩ := hSep
  obtain ⟨r,hr,hSmall⟩ := UniformSimpleApproximation.exists_scalar_mul_tolerance (3 : C) hη
  have hr0 : (0 : C) ≤ ofBase r := ofBase_le_iff.mpr hr.le
  have hRoom : (ofBase (r+r) : C)+ofBase r ≤ d.dist p y := calc
    _ = (3 : C)*ofBase r := by rw [ofBase_add]; ring
    _ ≤ cutAbs (3 : C)*ofBase r := cut_mul_le_mul_right (le_cutAbs _) hr0
    _ ≤ ofBase η := hSmall
    _ ≤ d.dist p y := ofBase_le_of_lower hSep
  have hRad : r < r+r := lt_add_of_pos_right r hr
  have hb : (ofBase (r+r) : C) ≤ d.dist p y := (le_add_of_nonneg_right hr0).trans hRoom
  let E : Set X := {x | d.dist p x ≤ ofBase r}
  have hE : MeasurableSet E := measurableSet_cutClosedBall_of_borel d em hBorel p r
  have hEM : E ∈ M.admitted := by
    rw [hAdmitted]
    exact ⟨hE,ofBase r,hr0,fun x hx => (d.symmetric x p).trans_le hx⟩
  have hFar (x : X) (hx : x ∈ E) : (ofBase (r+r) : C) ≤ d.dist y x := by
    have H := hRoom.trans ((d.triangle p x y).trans
      (BracketedReal.add_le_add hx (le_rfl : d.dist x y ≤ d.dist x y)))
    have hs := sub_le_sub_right H (ofBase r)
    have ht : (ofBase (r+r) : C) ≤ d.dist x y := by
      simpa only [add_sub_cancel_right,add_sub_cancel_left] using hs
    exact ht.trans_eq (d.symmetric x y)
  let c := φ (ofBase (r+r))-φ (ofBase r)
  have hc : HasPositiveLowerBound c := hφGap hr.le hRad hb
  have hD : HasPositiveLowerBound (ρ (ofBase r)-ρ (ofBase (r+r))) := hρGap hr.le hRad hb
  have hM := metricSwapDensity_mass_gap em μ M d p y hAdmitted ρ hρ hAnti hLaw R hT hi hCov
    E hEM (ofBase r) (ofBase (r+r)) hr0 (ofBase_le_iff.mpr (le_trans hr.le hRad.le))
    ⟨p,y,(ofBase_le_iff.mpr hRad.le).trans hb⟩ (fun _ hx => hx) hFar
  have hDom := metricSwapDensity_eventDominates em μ M d p y hBorel hAdmitted
    ρ hρ hAnti hLaw R hT hi hCov
  have hES : E ⊆ {x | d.dist p x ≤ d.dist y x} := by
    intro x hx
    exact hx.trans ((ofBase_le_iff.mpr hRad.le).trans (hFar x hx))
  have hCore (x : X) (hx : x ∈ E) :
      c ≤ posPart (φ (d.dist y x)-φ (d.dist p x)) := by
    exact (sub_le_sub
      (hMono _ _ (ofBase_le_iff.mpr (le_trans hr.le hRad.le)) (hFar x hx))
      (hMono _ _ (d.nonnegative p x) hx)).trans (le_posPart _)
  have hA (x : X) : φ (d.dist p (R.equiv x)) = φ (d.dist y x) := by
    rw [d.symmetric p (R.equiv x),R.radius_center,d.symmetric x y]
  have hB (x : X) : φ (d.dist y (R.equiv x)) = φ (d.dist p x) := by
    rw [d.symmetric y (R.equiv x),R.radius_competitor,d.symmetric x p]
  have hZero (x : X) (hx : x ∉ {x | d.dist p x ≤ d.dist y x}) :
      φ (d.dist y x) ≤ φ (d.dist p x) :=
    hMono _ _ (d.nonnegative y x) (FiniteMeasurablePartition.cut_le_of_not_ge hx)
  have H := finiteValue_exchange_gap em μ R.equiv hT hi
    (fun x => hφ _ (d.nonnegative p x)) (fun x => hφ _ (d.nonnegative y x))
    (measurableCutLowerRays_radial_monotone_nonnegative_ray em d hBorel p φ hMono)
    (measurableCutLowerRays_radial_monotone_nonnegative_ray em d hBorel y φ hMono)
    hFp hFy hA hB _ E hE hES hDom hZero hc.nonneg hCore
  refine ⟨r,hr,?_,hEM,
    hasPositiveLowerBound_mul hc (hasPositiveLowerBound_mul hD (hMass r hr hEM)),?_⟩
  · simpa only [ofBase_add] using hRoom
  · apply (cut_mul_le_mul_left hM hc.nonneg).trans
    apply le_sub_iff_add_le.mpr
    rw [_root_.add_comm]
    exact H

/-- Actual mean-set uniqueness with general exchanges and density decrease
only over the actual distance range. The finite volume restrictions and
their covariance remain explicit geometric data. -/
theorem symm_of_metricSwapWindowDensity (em : ∀ P : Prop, P ∨ ¬ P)
    (μ : CutMeasure X) (M : CutCoherentWindowMeasures X)
    (d : DistanceData C X) (p : X) (hBorel : CutBorelMeasurable d)
    (hAdmitted : M.admitted = cutMetricWindowSets d p)
    (ρ φ : C → C) (hρ : ∀ t, 0 ≤ t → 0 ≤ ρ t) (hφ : ∀ t, 0 ≤ t → 0 ≤ φ t)
    (hAnti : ∀ a b, 0 ≤ a → a ≤ b → WithinDistanceRange d b → ρ b ≤ ρ a)
    (hMono : ∀ a b, 0 ≤ a → a ≤ b → φ a ≤ φ b)
    (hρGap : ∀ y : X, ∀ {a b : Q}, 0 ≤ a → a < b → ofBase b ≤ d.dist p y →
      HasPositiveLowerBound (ρ (ofBase a)-ρ (ofBase b)))
    (hφGap : ∀ y : X, ∀ {a b : Q}, 0 ≤ a → a < b → ofBase b ≤ d.dist p y →
      HasPositiveLowerBound (φ (ofBase b)-φ (ofBase a)))
    (hLaw : HasCoherentWindowDensity μ M (fun x => ρ (d.dist p x)))
    (hEx : ∀ y, y ≠ p → ∃ R : CutMetricSwap d p y, ∃ hT : Measurable R.equiv,
      Measurable R.equiv.symm ∧ M.Covariant R.equiv hT (M.metric_preimage_admitted d p hAdmitted R.equiv hT R.isometry))
    (hMass : ∀ r : Q, 0 < r → ∀ hE : {x | d.dist p x ≤ ofBase r} ∈ M.admitted,
      HasPositiveLowerBound ((M.measure _ hE).value _ (M.measurable _ hE)))
    (hF : ∀ y, HasFiniteValue μ (fun x => φ (d.dist y x))) :
    radialMinimizers μ d φ = {p} := by
  apply symm_of_metricSwapEventGap em μ d hBorel φ hφ hMono hF p
  intro y hy
  obtain ⟨R,hT,hi,hCov⟩ := hEx y hy
  exact metricSwapDensity_eventGap em μ M d p y hy hBorel hAdmitted ρ φ
    hρ hAnti hMono (hρGap y) (hφGap y) hLaw R hT hi hCov hMass

/-- The strict hypotheses now have the article's profile form. No behavior
of the density beyond the distance interval is used in the comparison. -/
theorem symm_of_strictProfiles_metricSwaps (em : ∀ P : Prop, P ∨ ¬ P)
    (μ : CutMeasure X) (M : CutCoherentWindowMeasures X)
    (d : DistanceData C X) (p : X) (hBorel : CutBorelMeasurable d)
    (hAdmitted : M.admitted = cutMetricWindowSets d p)
    (ρ φ : C → C) (hρ : ∀ t, 0 ≤ t → 0 ≤ ρ t) (hφ : ∀ t, 0 ≤ t → 0 ≤ φ t)
    (hρStrict : StrictAntiOn ρ (metricDistanceInterval d))
    (hφStrict : StrictMonoOn φ (Ici 0))
    (hLaw : HasCoherentWindowDensity μ M (fun x => ρ (d.dist p x)))
    (hEx : ∀ y, y ≠ p → ∃ R : CutMetricSwap d p y, ∃ hT : Measurable R.equiv,
      Measurable R.equiv.symm ∧ M.Covariant R.equiv hT
        (M.metric_preimage_admitted d p hAdmitted R.equiv hT R.isometry))
    (hMass : ∀ r : Q, 0 < r → ∀ hE : {x | d.dist p x ≤ ofBase r} ∈ M.admitted,
      HasPositiveLowerBound ((M.measure _ hE).value _ (M.measurable _ hE)))
    (hF : ∀ y, HasFiniteValue μ (fun x => φ (d.dist y x))) :
    radialMinimizers μ d φ = {p} := by
  apply symm_of_metricSwapWindowDensity em μ M d p hBorel hAdmitted ρ φ hρ hφ
    (fun _ _ ha hab hb => strictAnti_distanceRange_antitone em d hρStrict ha hab hb)
    (fun _ _ ha hab => strictMono_nonnegative_monotone em hφStrict ha hab)
  · intro y a b ha hab hb
    exact strictAnti_distanceRange_gap em d hρStrict ha hab ⟨p,y,hb⟩
  · intro y a b ha hab hb
    exact strictMono_nonnegative_gap em hφStrict ha hab
  · exact hLaw
  · exact hEx
  · exact hMass
  · exact hF

/-- On a space of bounded diameter, strict decrease only on the supplied
bounding interval suffices; no monotone extension is assumed or chosen. -/
theorem symm_of_strictProfiles_boundedMetricSwaps (em : ∀ P : Prop, P ∨ ¬ P)
    (μ : CutMeasure X) (M : CutCoherentWindowMeasures X)
    (d : DistanceData C X) (p : X) (hBorel : CutBorelMeasurable d)
    (hAdmitted : M.admitted = cutMetricWindowSets d p)
    (D : C) (hBound : ∀ x y, d.dist x y ≤ D)
    (ρ φ : C → C) (hρ : ∀ t, 0 ≤ t → 0 ≤ ρ t) (hφ : ∀ t, 0 ≤ t → 0 ≤ φ t)
    (hρStrict : StrictAntiOn ρ (Icc 0 D)) (hφStrict : StrictMonoOn φ (Ici 0))
    (hLaw : HasCoherentWindowDensity μ M (fun x => ρ (d.dist p x)))
    (hEx : ∀ y, y ≠ p → ∃ R : CutMetricSwap d p y, ∃ hT : Measurable R.equiv,
      Measurable R.equiv.symm ∧ M.Covariant R.equiv hT
        (M.metric_preimage_admitted d p hAdmitted R.equiv hT R.isometry))
    (hMass : ∀ r : Q, 0 < r → ∀ hE : {x | d.dist p x ≤ ofBase r} ∈ M.admitted,
      HasPositiveLowerBound ((M.measure _ hE).value _ (M.measurable _ hE)))
    (hF : ∀ y, HasFiniteValue μ (fun x => φ (d.dist y x))) :
    radialMinimizers μ d φ = {p} := by
  apply symm_of_strictProfiles_metricSwaps em μ M d p hBorel hAdmitted ρ φ hρ hφ
    ?_ hφStrict hLaw hEx hMass hF
  intro a ha b hb hab
  obtain ⟨x,y,hxy⟩ := ha.2
  obtain ⟨u,v,huv⟩ := hb.2
  exact hρStrict ⟨ha.1,hxy.trans (hBound x y)⟩ ⟨hb.1,huv.trans (hBound u v)⟩ hab


omit [MeasurableSpace X] in
/-- In the generated metric Borel space both maps are measurable automatically. -/
theorem CutMetricSwap.borel_measurable {d : DistanceData C X} {p y : X}
    (R : CutMetricSwap d p y) :
    @Measurable X X (cutBorelSpace d) (cutBorelSpace d) R.equiv ∧
      @Measurable X X (cutBorelSpace d) (cutBorelSpace d) R.equiv.symm :=
  cutBorel_isometryEquiv_measurable d d R.equiv R.isometry

omit [MeasurableSpace X] in
/-- The native Borel endpoint: only the geometric covariance of the supplied
volume restrictions is required of each explicit isometry. Its measurability
and inverse measurability are derived, as are all profile gap hypotheses. -/
theorem symm_of_strictProfiles_cutBorelMetricSwaps
    (em : ∀ P : Prop, P ∨ ¬ P) (d : DistanceData C X) (p : X) :
    letI : MeasurableSpace X := cutBorelSpace d
    ∀ (μ : CutMeasure X) (M : CutCoherentWindowMeasures X)
      (hAdmitted : M.admitted = cutMetricWindowSets d p)
      (ρ φ : C → C),
    (∀ t, 0 ≤ t → 0 ≤ ρ t) → (∀ t, 0 ≤ t → 0 ≤ φ t) →
    StrictAntiOn ρ (metricDistanceInterval d) → StrictMonoOn φ (Ici 0) →
    HasCoherentWindowDensity μ M (fun x => ρ (d.dist p x)) →
    (∀ y, y ≠ p → ∃ R : CutMetricSwap d p y,
      M.Covariant R.equiv R.borel_measurable.1
        (M.metric_preimage_admitted d p hAdmitted R.equiv R.borel_measurable.1 R.isometry)) →
    (∀ r : Q, 0 < r → ∀ hE : {x | d.dist p x ≤ ofBase r} ∈ M.admitted,
      HasPositiveLowerBound ((M.measure _ hE).value _ (M.measurable _ hE))) →
    (∀ y, HasFiniteValue μ (fun x => φ (d.dist y x))) →
    radialMinimizers μ d φ = {p} := by
  let : MeasurableSpace X := cutBorelSpace d
  intro μ M hAdmitted ρ φ hρ hφ hρStrict hφStrict hLaw hEx hMass hF
  apply symm_of_strictProfiles_metricSwaps em μ M d p (cutBorelSpace_open_measurable d)
    hAdmitted ρ φ hρ hφ hρStrict hφStrict hLaw ?_ hMass hF
  intro y hy
  obtain ⟨R,hR⟩ := hEx y hy
  exact ⟨R,R.borel_measurable.1,R.borel_measurable.2,hR⟩

end PhiMeans.ChoiceFree.PHI1
