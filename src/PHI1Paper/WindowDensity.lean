module

public import PHI1Paper.ExchangeDominance
public import PHI1Paper.SupportIntegral
public import PHI1Paper.CoherentMetricWindows
public import PHI1Paper.MeasureExhaustion

@[expose] public section

/-! # Radial density laws on coherent finite volume restrictions

The density equation is required only on bounded measurable events. The
reference volume may have infinite total mass. Finite-measure continuity
extends the local comparison to all events; no exhaustion is selected.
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
variable {X : Type*} [MeasurableSpace X]

/-- The actual density equation on each admitted finite restriction. It is
an equality of lower integrals and event masses, not an objective formula. -/
def HasCoherentWindowDensity (μ : CutMeasure X) (M : CutCoherentWindowMeasures X)
    (w : X → C) : Prop :=
  ∀ E : Set X, ∀ hE : E ∈ M.admitted,
    lowerIntegral (M.measure E hE) w = {r : Q | (μ.value E (M.measurable E hE)).lower r}

/-- Coherence forces the restriction to be supported on its own window. -/
theorem coherentWindow_compl_null (em : ∀ P : Prop, P ∨ ¬ P) (M : CutCoherentWindowMeasures X)
    (E : Set X) (hE : E ∈ M.admitted) :
    (M.measure E hE).value Eᶜ (M.measurable E hE).compl = 0 := by
  have he : Eᶜ ∩ E = ∅ := Set.ext (fun x =>
    ⟨fun hx => (hx.1 hx.2).elim,False.elim⟩)
  exact (M.coherent E E hE hE (fun _ hx => hx) Eᶜ
    (M.measurable E hE).compl (he.symm ▸ MeasurableSet.empty)).trans
    (((M.measure E hE).value_congr he _ MeasurableSet.empty).trans (M.measure E hE).value_empty)

private theorem bounded_hasFiniteValue (νE : CutMeasure X) {f : X → C} {B : C}
    (hB : ∀ x, f x ≤ B) : HasFiniteValue νE f := by
  refine ⟨B*νE.total,fun s hs => ?_⟩
  have H := CutSimpleFunction.integral_mono νE (t := CutSimpleFunction.const B)
    (fun x => (hs x).2.trans (hB x))
  rwa [CutSimpleFunction.integral_const] at H

private theorem cut_eq_of_lower_eq {a b : C}
    (h : {r : Q | a.lower r} = {r : Q | b.lower r}) : a=b :=
  BracketedReal.le_antisymm (fun r hr => (Set.ext_iff.mp h r).mp hr)
    (fun r hr => (Set.ext_iff.mp h r).mpr hr)

theorem coherentWindowDensity_value (em : ∀ P : Prop, P ∨ ¬ P)
    (μ : CutMeasure X) (M : CutCoherentWindowMeasures X) {w : X → C}
    (hLaw : HasCoherentWindowDensity μ M w) (E : Set X) (hE : E ∈ M.admitted)
    (hw : ∀ x, 0 ≤ w x) (hF : HasFiniteValue (M.measure E hE) w) :
    finiteValue em (M.measure E hE) w hw hF = μ.value E (M.measurable E hE) :=
  cut_eq_of_lower_eq ((finiteValue_lower em (M.measure E hE) hw hF).symm.trans (hLaw E hE))

/-- Pulling a finite restriction through an exchange derives the density of
the pushed measure on each bounded event. -/
theorem coherentWindowDensity_map_value (em : ∀ P : Prop, P ∨ ¬ P)
    (μ : CutMeasure X) (M : CutCoherentWindowMeasures X) {w g : X → C}
    (hLaw : HasCoherentWindowDensity μ M w) (e : X ≃ X)
    (he : Measurable e) (hi : Measurable e.symm)
    (E : Set X) (hE : E ∈ M.admitted) (hPre : e ⁻¹' E ∈ M.admitted)
    (hCov : (M.measure (e ⁻¹' E) hPre).map e he = M.measure E hE)
    (hComp : ∀ x, g (e x) = w x) (hg : ∀ x, 0 ≤ g x)
    (hG : HasFiniteValue (M.measure E hE) g) :
    finiteValue em (M.measure E hE) g hg hG = (μ.map e he).value E (M.measurable E hE) := by
  apply cut_eq_of_lower_eq
  rw [← finiteValue_lower em (M.measure E hE) hg hG]
  calc
    lowerIntegral (M.measure E hE) g =
        lowerIntegral ((M.measure (e ⁻¹' E) hPre).map e he) g := by rw [hCov]
    _ = lowerIntegral (M.measure (e ⁻¹' E) hPre) (fun x => g (e x)) :=
      lowerIntegral_map_equiv _ e he hi g
    _ = lowerIntegral (M.measure (e ⁻¹' E) hPre) w := lowerIntegral_congr _ hComp
    _ = {r : Q | ((μ.map e he).value E (M.measurable E hE)).lower r} := hLaw _ hPre

/-- Comparison on all bounded measurable events extends to arbitrary
measurable events by the canonical integer balls. -/
theorem eventDominatesOn_of_metricWindows (em : ∀ P : Prop, P ∨ ¬ P)
    (μ ν : CutMeasure X) (d : DistanceData C X) (p : X)
    (hBorel : CutBorelMeasurable d) (S : Set X)
    (hDom : ∀ E : Set X, ∀ hE : E ∈ cutMetricWindowSets d p,
      E ⊆ S → ν.value E hE.1 ≤ μ.value E hE.1) : EventDominatesOn μ ν S := by
  intro E hE hES
  let K := fun n => E ∩ cutIntegerClosedBall d p n
  have hK (n : ℕ) : MeasurableSet (K n) := measurableSet_inter_of_em em hE
    (measurableSet_cutClosedBall_of_borel d em hBorel p ((n+1 : ℕ) : Q))
  have hMono : ∀ ⦃i j : ℕ⦄, i ≤ j → K i ⊆ K j :=
    fun _ _ hij _ hx => ⟨hx.1,cutIntegerClosedBall_monotone d p hij hx.2⟩
  have hUnion : (⋃ n, K n) = E := by
    apply Set.ext
    intro x
    constructor
    · intro hx
      obtain ⟨n,hn⟩ := Set.mem_iUnion.mp hx
      exact hn.1
    · intro hx
      have hxU : x ∈ ⋃ n, cutIntegerClosedBall d p n := by rw [iUnion_cutIntegerClosedBall]; trivial
      obtain ⟨n,hn⟩ := Set.mem_iUnion.mp hxU
      exact Set.mem_iUnion.mpr ⟨n,hx,hn⟩
  have hL := CutMeasure.isLUB_value_iUnion_of_monotone_of_excludedMiddle ν em K hK hMono
  have hBound : ν.value (⋃ n, K n) (MeasurableSpace.measurableSet_iUnion _ K hK) ≤ μ.value E hE := by
    apply hL.2
    rintro _ ⟨n,rfl⟩
    have hr : (0 : C) ≤ ofBase ((n+1 : ℕ) : Q) := by
      apply ofBase_le_iff.mpr
      exact constructiveRational_natCast_nonnegative (n+1)
    have hWin : K n ∈ cutMetricWindowSets d p :=
      ⟨hK n,ofBase ((n+1 : ℕ) : Q),hr,fun x hx => (d.symmetric x p).trans_le hx.2⟩
    exact (hDom (K n) hWin (fun _ hx => hES hx.1)).trans
      (CutMeasure.value_le_subset_of_em em μ (hK n) hE (fun _ hx => hx.1))
  exact (ν.value_congr hUnion.symm hE _).trans_le hBound

/-- Event domination is derived from the radial density equation and
covariance of finite volume restrictions. No global finite volume occurs. -/
theorem coherentRadialDensity_eventDominates (em : ∀ P : Prop, P ∨ ¬ P)
    (μ : CutMeasure X) (M : CutCoherentWindowMeasures X)
    (d : DistanceData C X) (p y : X) (hBorel : CutBorelMeasurable d)
    (hAdmitted : M.admitted = cutMetricWindowSets d p)
    (ρ : C → C) (hρ : ∀ t, 0 ≤ t → 0 ≤ ρ t)
    (hAnti : ∀ a b, 0 ≤ a → a ≤ b → ρ b ≤ ρ a)
    (hLaw : HasCoherentWindowDensity μ M (fun x => ρ (d.dist p x)))
    (R : CutMetricExchange d p y) (hT : Measurable R.equiv)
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
    bounded_hasFiniteValue νE (fun x => hAnti 0 _ le_rfl (d.nonnegative p x))
  have hG : HasFiniteValue νE (fun x => ρ (d.dist y x)) :=
    bounded_hasFiniteValue νE (fun x => hAnti 0 _ le_rfl (d.nonnegative y x))
  have hV := coherentWindowDensity_value em μ M hLaw E hEM hf hF
  have hW := coherentWindowDensity_map_value em μ M hLaw R.equiv hT hT E hEM
    (M.metric_preimage_admitted d p hAdmitted R.equiv hT R.isometry E hEM)
    (hCov E hEM) (fun x => by
      change ρ (d.dist y (R.map x)) = _
      rw [d.symmetric y (R.map x),R.radius_competitor,d.symmetric x p]) hg hG
  rw [← hV,← hW]
  have H := support_finiteValue_le_add em νE (M.measurable E hEM)
    (coherentWindow_compl_null em M E hEM) hg hf hG hF (e := 0) le_rfl
    (fun x hx => (hAnti _ _ (d.nonnegative p x) (hES hx)).trans_eq (_root_.add_zero _).symm)
  simpa only [zero_mul,_root_.add_zero] using H


/-- A local lower density bound and an upper bound for the exchanged
density give a quantitative gap between actual event masses. -/
theorem coherentRadialDensity_mass_gap (em : ∀ P : Prop, P ∨ ¬ P)
    (μ : CutMeasure X) (M : CutCoherentWindowMeasures X)
    (d : DistanceData C X) (p y : X)
    (hAdmitted : M.admitted = cutMetricWindowSets d p)
    (ρ : C → C) (hρ : ∀ t, 0 ≤ t → 0 ≤ ρ t)
    (hAnti : ∀ a b, 0 ≤ a → a ≤ b → ρ b ≤ ρ a)
    (hLaw : HasCoherentWindowDensity μ M (fun x => ρ (d.dist p x)))
    (R : CutMetricExchange d p y) (hT : Measurable R.equiv)
    (hCov : M.Covariant R.equiv hT
      (M.metric_preimage_admitted d p hAdmitted R.equiv hT R.isometry))
    (E : Set X) (hE : E ∈ M.admitted) (a b : C) (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hNear : ∀ x ∈ E, d.dist p x ≤ a) (hFar : ∀ x ∈ E, b ≤ d.dist y x) :
    (ρ a-ρ b)*(M.measure E hE).value E (M.measurable E hE) ≤
      μ.value E (M.measurable E hE)-(μ.map R.equiv hT).value E (M.measurable E hE) := by
  let νE := M.measure E hE
  have hf (x : X) : 0 ≤ ρ (d.dist p x) := hρ _ (d.nonnegative p x)
  have hg (x : X) : 0 ≤ ρ (d.dist y x) := hρ _ (d.nonnegative y x)
  have hF : HasFiniteValue νE (fun x => ρ (d.dist p x)) :=
    bounded_hasFiniteValue νE (fun x => hAnti 0 _ le_rfl (d.nonnegative p x))
  have hG : HasFiniteValue νE (fun x => ρ (d.dist y x)) :=
    bounded_hasFiniteValue νE (fun x => hAnti 0 _ le_rfl (d.nonnegative y x))
  have hV := coherentWindowDensity_value em μ M hLaw E hE hf hF
  have hW := coherentWindowDensity_map_value em μ M hLaw R.equiv hT hT E hE
    (M.metric_preimage_admitted d p hAdmitted R.equiv hT R.isometry E hE)
    (hCov E hE) (fun x => by
      change ρ (d.dist y (R.map x)) = _
      rw [d.symmetric y (R.map x),R.radius_competitor,d.symmetric x p]) hg hG
  have hLo := finiteValue_ge_mul_mass em νE hf hF E (M.measurable E hE) (hρ a ha)
    (fun x hx => hAnti _ _ (d.nonnegative p x) (hNear x hx))
  have hHi := support_finiteValue_le_const em νE (M.measurable E hE)
    (coherentWindow_compl_null em M E hE) hg hG (hρ b hb)
    (fun x hx => hAnti _ _ hb (hFar x hx))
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
theorem coherentRadialDensity_exchangeEventGap (em : ∀ P : Prop, P ∨ ¬ P)
    (μ : CutMeasure X) (M : CutCoherentWindowMeasures X)
    (d : DistanceData C X) (p y : X) (hy : y ≠ p) (hBorel : CutBorelMeasurable d)
    (hAdmitted : M.admitted = cutMetricWindowSets d p)
    (ρ φ : C → C) (hρ : ∀ t, 0 ≤ t → 0 ≤ ρ t)
    (hAnti : ∀ a b, 0 ≤ a → a ≤ b → ρ b ≤ ρ a)
    (hMono : ∀ a b, 0 ≤ a → a ≤ b → φ a ≤ φ b)
    (hρGap : ∀ {a b : Q}, 0 ≤ a → a < b → ofBase b ≤ d.dist p y →
      HasPositiveLowerBound (ρ (ofBase a)-ρ (ofBase b)))
    (hφGap : ∀ {a b : Q}, 0 ≤ a → a < b → ofBase b ≤ d.dist p y →
      HasPositiveLowerBound (φ (ofBase b)-φ (ofBase a)))
    (hLaw : HasCoherentWindowDensity μ M (fun x => ρ (d.dist p x)))
    (R : CutMetricExchange d p y) (hT : Measurable R.equiv)
    (hCov : M.Covariant R.equiv hT
      (M.metric_preimage_admitted d p hAdmitted R.equiv hT R.isometry))
    (hMass : ∀ r : Q, 0 < r → ∀ hE : {x | d.dist p x ≤ ofBase r} ∈ M.admitted,
      HasPositiveLowerBound ((M.measure _ hE).value _ (M.measurable _ hE))) :
    ExchangeEventGap μ d φ p y := by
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
  have hM := coherentRadialDensity_mass_gap em μ M d p y hAdmitted ρ hρ hAnti hLaw R hT hCov
    E hEM (ofBase r) (ofBase (r+r)) hr0 (ofBase_le_iff.mpr (le_trans hr.le hRad.le))
    (fun _ hx => hx) hFar
  refine ⟨R,hT,coherentRadialDensity_eventDominates em μ M d p y hBorel hAdmitted ρ hρ hAnti hLaw R hT hCov,
    E,hE,c,?_,hc,(hasPositiveLowerBound_mul hD (hMass r hr hEM)).mono hM,?_⟩
  · intro x hx
    exact hx.trans ((ofBase_le_iff.mpr hRad.le).trans (hFar x hx))
  · intro x hx
    exact (sub_le_sub
      (hMono _ _ (ofBase_le_iff.mpr (le_trans hr.le hRad.le)) (hFar x hx))
      (hMono _ _ (d.nonnegative p x) hx)).trans (le_posPart _)

/-- Actual mean-set uniqueness from a radial density law on coherent finite
volume restrictions. The remaining geometric input is the construction of
those restrictions and their exchange covariance for a Riemannian space. -/
theorem symm_of_coherentWindowDensity (em : ∀ P : Prop, P ∨ ¬ P)
    (μ : CutMeasure X) (M : CutCoherentWindowMeasures X)
    (d : DistanceData C X) (p : X) (hBorel : CutBorelMeasurable d)
    (hAdmitted : M.admitted = cutMetricWindowSets d p)
    (ρ φ : C → C) (hρ : ∀ t, 0 ≤ t → 0 ≤ ρ t) (hφ : ∀ t, 0 ≤ t → 0 ≤ φ t)
    (hAnti : ∀ a b, 0 ≤ a → a ≤ b → ρ b ≤ ρ a)
    (hMono : ∀ a b, 0 ≤ a → a ≤ b → φ a ≤ φ b)
    (hρGap : ∀ y : X, ∀ {a b : Q}, 0 ≤ a → a < b → ofBase b ≤ d.dist p y →
      HasPositiveLowerBound (ρ (ofBase a)-ρ (ofBase b)))
    (hφGap : ∀ y : X, ∀ {a b : Q}, 0 ≤ a → a < b → ofBase b ≤ d.dist p y →
      HasPositiveLowerBound (φ (ofBase b)-φ (ofBase a)))
    (hLaw : HasCoherentWindowDensity μ M (fun x => ρ (d.dist p x)))
    (hEx : ∀ y, y ≠ p → ∃ R : CutMetricExchange d p y, ∃ hT : Measurable R.equiv,
      M.Covariant R.equiv hT (M.metric_preimage_admitted d p hAdmitted R.equiv hT R.isometry))
    (hMass : ∀ r : Q, 0 < r → ∀ hE : {x | d.dist p x ≤ ofBase r} ∈ M.admitted,
      HasPositiveLowerBound ((M.measure _ hE).value _ (M.measurable _ hE)))
    (hF : ∀ y, HasFiniteValue μ (fun x => φ (d.dist y x))) :
    radialMinimizers μ d φ = {p} := by
  apply symm_of_exchange_eventGap em μ d hBorel φ hφ hMono hF p
  intro y hy
  obtain ⟨R,hT,hCov⟩ := hEx y hy
  exact coherentRadialDensity_exchangeEventGap em μ M d p y hy hBorel hAdmitted ρ φ
    hρ hAnti hMono (hρGap y) (hφGap y) hLaw R hT hCov hMass

end PhiMeans.ChoiceFree.PHI1
