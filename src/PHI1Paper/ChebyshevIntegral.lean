module

public import PHI1Paper.SupportIntegral
public import PHI1Paper.PowerTangent
public import PHI1Paper.Native.ChoiceFreeFiniteChebyshev
public import PHI1Paper.Native.ChoiceFreeCompactChebyshev
public import PHI1Paper.ProperSupportCore
public import PHI1Paper.Population
public import PHI1Paper.HausdorffDistance

@[expose] public section

namespace PhiMeans.ChoiceFree.PHI1
open Set BracketedReal ExtendedCutIntegral PHI1ACFree.CompactAnalysis
set_option autoImplicit false
universe u
local notation "C" => CutReal
local notation "Q" => ConstructiveRational
local notation "q" => (ofBase : Q → C)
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

/- The following two power estimates are reproduced from
`ChoiceFreeCutProperChebyshevPowerIntegrability` so this endpoint imports only
the analytic power facts, without the unrelated normal-chart construction.
Their proof terms are included in this module's strict axiom audit. -/
private theorem power_increase_le_of_bounded (p : C) (hp : 1 ≤ p)
    (B : PositiveCut) {u v : C} (hu : 0 ≤ u) (huv : u ≤ v) (hvB : v ≤ B.1) :
    cutNonnegativePower p hp v - cutNonnegativePower p hp u ≤
      (p * (cutPower B (p-1)).1) * (v-u) := by
  apply BracketedReal.le_of_not_not_le
  intro hn
  have hnV : ¬ HasPositiveLowerBound v := by
    intro hv
    apply hn
    let V : PositiveCut := ⟨v,hv⟩
    have hTan := cutNonnegativePower_tangent_le p hp V hu
    change (cutPower V p).1 + p * (cutPower V (p-1)).1 * (u-v) ≤
      cutNonnegativePower p hp u at hTan
    rw [← cutNonnegativePower_eq_of_positive p hp V] at hTan
    have hRise :
        cutNonnegativePower p hp v - cutNonnegativePower p hp u ≤
          (p * (cutPower V (p-1)).1) * (v-u) := by
      apply sub_le_iff_le_add.mpr
      have h := le_sub_iff_add_le.mpr hTan
      exact h.trans_eq (by ring)
    have hSlope : p * (cutPower V (p-1)).1 ≤ p * (cutPower B (p-1)).1 :=
      mul_le_mul_of_nonneg_left (cutPower_monotone_base (sub_nonneg.mpr hp) hvB)
        ((ofBase_le_iff.mpr (by decide : (0 : Q) ≤ 1)).trans hp)
    exact hRise.trans (mul_le_mul_of_nonneg_right hSlope (sub_nonneg.mpr huv))
  have hv : v = 0 := BracketedReal.le_antisymm (cut_le_zero_of_not_hasPositiveLowerBound hnV)
    (hu.trans huv)
  have hu' : u = 0 := BracketedReal.le_antisymm (huv.trans_eq hv) hu
  subst v
  subst u
  apply hn
  rw [sub_self, sub_self, mul_zero]

/-- On bounded nonnegative intervals a cut-valued power of exponent
at least one is Lipschitz. The tangent at each positive base gives
a slope bounded by (pB^{p-1}), including the zero endpoint. -/
theorem chebyshev_power_localLipschitz (p : C) (hp : 1 ≤ p) (b : C) (hb : 0 ≤ b) :
    ∃ L : C, 0 ≤ L ∧ ∀ u v : C, 0 ≤ u → u ≤ b → 0 ≤ v → v ≤ b →
      cutDistanceData.dist (cutNonnegativePower p hp u) (cutNonnegativePower p hp v) ≤
        L * cutDistanceData.dist u v := by
  let B : PositiveCut := ⟨b+1, (ofBase_hasPositiveLowerBound (by decide : (0 : Q) < 1)).mono
    (le_add_of_nonneg_left hb)⟩
  let L := p * (cutPower B (p-1)).1
  have hL : 0 ≤ L := mul_nonneg ((ofBase_le_iff.mpr (by decide : (0 : Q) ≤ 1)).trans hp)
    (cutPower B (p-1)).2.nonneg
  have hB : b ≤ B.1 := le_add_of_nonneg_right (ofBase_le_iff.mpr (by decide : (0 : Q) ≤ 1))
  let f := cutNonnegativePower p hp
  have hOneSide (u v : C) (hu : 0 ≤ u) (huB : u ≤ b) :
      f u ≤ f v + L * cutDistanceData.dist u v := by
    apply BracketedReal.le_of_not_not_le
    intro hn
    have hvu : v ≤ u := FiniteMeasurablePartition.cut_le_of_not_ge (fun huv => hn
      ((cutNonnegativePower_monotone p hp huv).trans
        (le_add_of_nonneg_right (mul_nonneg hL (cutDistanceData.nonnegative u v)))))
    apply hn
    have hRise : f u-f v ≤ L*(u-v) := by
      apply BracketedReal.le_of_not_not_le
      intro hn'
      have hnot : ¬ 0 ≤ v := fun hv =>
        hn' (power_increase_le_of_bounded p hp B hv hvu (huB.trans hB))
      have hv : v ≤ 0 := FiniteMeasurablePartition.cut_le_of_not_ge hnot
      have h := power_increase_le_of_bounded p hp B (u := 0) le_rfl hu (huB.trans hB)
      change f u - f 0 ≤ L * (u-0) at h
      have hvZero : f v = f 0 := (cutNonnegativePower_eq_zero hp hv).trans
        (cutNonnegativePower_eq_zero hp (le_rfl : (0 : C) ≤ 0)).symm
      apply hn'
      rw [hvZero]
      exact h.trans (mul_le_mul_of_nonneg_left (sub_le_sub_left hv _) hL)
    have hDiff : f u-f v ≤ L * cutDistanceData.dist u v :=
      hRise.trans (mul_le_mul_of_nonneg_left (le_cutAbs (u-v)) hL)
    have hBack := BracketedReal.add_le_add hDiff (BracketedReal.le_refl (f v))
    rwa [sub_add_cancel, _root_.add_comm _ (f v)] at hBack
  refine ⟨L,hL,fun u v hu huB hv hvB => (cutDistanceData_dist_le_iff
    (mul_nonneg hL (cutDistanceData.nonnegative u v))).mpr ?_⟩
  exact ⟨hOneSide u v hu huB, (hOneSide v u hv hvB).trans_eq (by
    rw [cutDistanceData.symmetric v u])⟩


private theorem realPower_eventually_compare {a w δ : Q} (ha : 0 < a) (hw : 0 < w) (hδ : 0 < δ) :
    ∃ N : ℕ, ∀ {p : C} (hp : 1 ≤ p), (N : C) ≤ p →
      ¬ ofBase w * cutNonnegativePower p hp (ofBase (a+δ)) ≤ cutNonnegativePower p hp (ofBase a) := by
  obtain ⟨N,hN⟩ := exists_pow_radius_threshold ha.le hw hδ (1 : Q)
  refine ⟨N,fun {p} hp hpN hrev => ?_⟩
  let A : PositiveCut := ⟨ofBase a,ofBase_hasPositiveLowerBound ha⟩
  let B : PositiveCut := ⟨ofBase (a+δ),ofBase_hasPositiveLowerBound (add_pos ha hδ)⟩
  let pTail := p-(N : C)
  have hq : 0 ≤ pTail := sub_nonneg.mpr hpN
  have he : p = (N : C)+pTail := by unfold pTail; ring
  have hA : cutNonnegativePower p hp (ofBase a) = (ofBase (a^N) : C)*(cutPower A pTail).1 := by
    calc
      _ = (cutPower A p).1 := cutNonnegativePower_eq_of_positive p hp A
      _ = (cutPower A (N : C)).1*(cutPower A pTail).1 := by rw [he,cutPower_add_exponent]
      _ = _ := by rw [cutPower_natCast_eq,show ofBase (_^N) = _ from map_pow (ofBaseRingHom : Q →+* C) _ N]; rfl
  have hB : cutNonnegativePower p hp (ofBase (a+δ)) =
      (ofBase ((a+δ)^N) : C)*(cutPower B pTail).1 := by
    calc
      _ = (cutPower B p).1 := cutNonnegativePower_eq_of_positive p hp B
      _ = (cutPower B (N : C)).1*(cutPower B pTail).1 := by rw [he,cutPower_add_exponent]
      _ = _ := by rw [cutPower_natCast_eq,show ofBase (_^N) = _ from map_pow (ofBaseRingHom : Q →+* C) _ N]; rfl
  have hAB : A.1 ≤ B.1 := ofBase_le_iff.mpr (le_add_of_nonneg_right hδ.le)
  have hW : (0 : C) ≤ ofBase (w*(a+δ)^N) :=
    ofBase_le_iff.mpr (mul_nonneg hw.le (pow_nonneg (add_pos ha hδ).le _))
  have h := mul_le_mul_of_nonneg_left (cutPower_monotone_base hq hAB) hW
  rw [hA,hB,← mul_assoc,← ofBase_mul] at hrev
  have hv := le_of_cut_mul_le_mul_right (cutPower A pTail).2 (h.trans hrev)
  have hStrict := hN N (Nat.le_refl N)
  rw [one_mul] at hStrict
  exact (not_le_of_gt hStrict) (ofBase_le_iff.mp hv)

variable {X : Type u} [MeasurableSpace X]

/-- The actual metric support in a proper metric has full mass and is nonempty. -/
theorem chebyshev_support_facts (em : ∀ P : Prop, P ∨ ¬ P)
    (μ : CutMeasure X) (hProb : μ.total = 1) (d : DistanceData C X)
    (hBorel : CutBorelMeasurable d) (hProper : ProperMetric d) :
    (cutMeasureSupport d μ).Nonempty ∧
      μ.value (cutMeasureSupport d μ)ᶜ (measurableSet_cutMeasureSupport d μ hBorel).compl = 0 := by
  obtain ⟨z⟩ := probability_nonempty em μ hProb
  exact ⟨cutMeasureSupport_nonempty_of_proper d μ em hBorel z (hProper z)
      (by rw [hProb]; exact ofBase_hasPositiveLowerBound ConstructiveRational.zero_lt_fraction_one),
    cutMeasureSupport_compl_null_of_proper d μ em hBorel z (hProper z)⟩

/-- No sequence of nets is selected from compactness. -/
theorem chebyshev_finiteNets (d : DistanceData C X) {K : Set X}
    (hCompact : HasFiniteCutOpenSubcovers.{u,u} d K) : HasFiniteDistanceNets d K := by
  intro r hr
  obtain ⟨L,hL⟩ := compact_exists_finite_net d hCompact hr
  refine ⟨L.map Subtype.val,?_,?_⟩
  · intro y hy
    obtain ⟨t,_,rfl⟩ := List.mem_map.mp hy
    exact t.property
  · intro y hy
    obtain ⟨t,ht,hd⟩ := hL y hy
    exact ⟨t.val,List.mem_map.mpr ⟨t,ht,rfl⟩,hd⟩

/-- Every support ball in a single finite net has a common positive
rational mass bound. All events are genuine measurable open balls. -/
theorem chebyshev_positiveNetMass (em : ∀ P : Prop, P ∨ ¬ P)
    (μ : CutMeasure X) (d : DistanceData C X) (hBorel : CutBorelMeasurable d)
    {r : Q} (hr : 0 < r) (L : List X) (hL : ∀ y ∈ L, y ∈ cutMeasureSupport d μ) :
    ∃ w : Q, 0 < w ∧ ∀ y ∈ L,
      q w ≤ μ.value (cutRationalOpenBall d y r)
        (hBorel _ (isCutOpenIn_cutRationalOpenBall d univ y r)) := by
  induction L with
  | nil => exact ⟨1,ConstructiveRational.zero_lt_fraction_one,fun y hy => (List.not_mem_nil hy).elim⟩
  | cons y L ih =>
    obtain ⟨w,hw,hTail⟩ := ih (fun z hz => hL z (List.mem_cons_of_mem _ hz))
    obtain ⟨b,hb,hbMass⟩ := (mem_cutMeasureSupport_iff_openBall_mass_positive d μ em hBorel y).mp
      (hL y List.mem_cons_self) r hr
    refine ⟨min b w,lt_min hb hw,fun z hz => ?_⟩
    rcases List.mem_cons.mp hz with rfl | hz
    · exact (ofBase_le_iff.mpr (min_le_left b w)).trans (ofBase_le_of_lower hbMass)
    · exact (ofBase_le_iff.mpr (min_le_right b w)).trans (hTail z hz)

/-- All powers have finite lower integrals on compact full-mass support. -/
theorem chebyshev_power_finite (em : ∀ P : Prop, P ∨ ¬ P)
    (μ : CutMeasure X) (d : DistanceData C X) {K : Set X} (hK : K.Nonempty)
    (hNet : HasFiniteDistanceNets d K) (hMeas : MeasurableSet K)
    (hNull : μ.value Kᶜ hMeas.compl = 0) (p : C) (hp : 1 ≤ p) (x : X) :
    HasFiniteValue μ (fun y => cutNonnegativePower p hp (d.dist x y)) :=
  support_hasFiniteValue_of_bound em μ hMeas hNull
    (cutNonnegativePower_nonneg p hp (supportRadius d hK hNet x))
    (fun y hy => cutNonnegativePower_monotone p hp
      ((supportRadius_isLUB d hK hNet x).1 ⟨y,hy,rfl⟩))

/-- Actual lower integral of the real power, not a represented L1 integral. -/
def chebyshev_powerObjective (em : ∀ P : Prop, P ∨ ¬ P)
    (μ : CutMeasure X) (d : DistanceData C X) {K : Set X} (hK : K.Nonempty)
    (hNet : HasFiniteDistanceNets d K) (hMeas : MeasurableSet K)
    (hNull : μ.value Kᶜ hMeas.compl = 0) (p : C) (hp : 1 ≤ p) : X → C :=
  finiteRadialObjective em μ d (cutNonnegativePower p hp)
    (fun t _ => cutNonnegativePower_nonneg p hp t)
    (chebyshev_power_finite em μ d hK hNet hMeas hNull p hp)

/-- Upper bound by any radius containing the support. -/
theorem chebyshev_powerObjective_upper (em : ∀ P : Prop, P ∨ ¬ P)
    (μ : CutMeasure X) (hProb : μ.total = 1) (d : DistanceData C X)
    {K : Set X} (hK : K.Nonempty) (hNet : HasFiniteDistanceNets d K)
    (hMeas : MeasurableSet K) (hNull : μ.value Kᶜ hMeas.compl = 0)
    (p : C) (hp : 1 ≤ p) (x : X) {a : C} (ha : supportRadius d hK hNet x ≤ a) :
    chebyshev_powerObjective em μ d hK hNet hMeas hNull p hp x ≤ cutNonnegativePower p hp a := by
  have H := support_finiteValue_le_const em μ hMeas hNull
    (fun y => cutNonnegativePower_nonneg p hp (d.dist x y))
    (chebyshev_power_finite em μ d hK hNet hMeas hNull p hp x)
    (cutNonnegativePower_nonneg p hp a) (fun y hy => cutNonnegativePower_monotone p hp
      (((supportRadius_isLUB d hK hNet x).1 ⟨y,hy,rfl⟩).trans ha))
  rw [hProb,mul_one] at H
  exact H

/-- Lower bound obtained from any single measurable event. -/
theorem chebyshev_powerObjective_lower (em : ∀ P : Prop, P ∨ ¬ P)
    (μ : CutMeasure X) (d : DistanceData C X)
    {K : Set X} (hK : K.Nonempty) (hNet : HasFiniteDistanceNets d K)
    (hMeas : MeasurableSet K) (hNull : μ.value Kᶜ hMeas.compl = 0)
    (p : C) (hp : 1 ≤ p) (x : X) (E : Set X) (hE : MeasurableSet E)
    {b : C} (hb : ∀ y ∈ E, b ≤ d.dist x y) :
    cutNonnegativePower p hp b * μ.value E hE ≤ chebyshev_powerObjective em μ d hK hNet hMeas hNull p hp x :=
  finiteValue_ge_mul_mass em μ (fun y => cutNonnegativePower_nonneg p hp (d.dist x y))
    (chebyshev_power_finite em μ d hK hNet hMeas hNull p hp x) E hE
    (cutNonnegativePower_nonneg p hp b) (fun y hy => cutNonnegativePower_monotone p hp (hb y hy))

/-- High-power sublevel comparison for all real p >= 1, using actual
lower integrals and the metric support's open-ball masses. -/
theorem chebyshev_eventually_radius_compare (em : ∀ P : Prop, P ∨ ¬ P)
    (μ : CutMeasure X) (hProb : μ.total = 1) (d : DistanceData C X)
    (hBorel : CutBorelMeasurable d)
    (hK : (cutMeasureSupport d μ).Nonempty)
    (hNet : HasFiniteDistanceNets d (cutMeasureSupport d μ))
    (hNull : μ.value (cutMeasureSupport d μ)ᶜ (measurableSet_cutMeasureSupport d μ hBorel).compl = 0)
    (x₀ : X) {ε : Q} (hε : 0 < ε) :
    ∃ N : ℕ, ∀ (p : C) (hp : 1 ≤ p), (N : C) ≤ p → ∀ x : X,
      chebyshev_powerObjective em μ d hK hNet (measurableSet_cutMeasureSupport d μ hBorel) hNull p hp x ≤
      chebyshev_powerObjective em μ d hK hNet (measurableSet_cutMeasureSupport d μ hBorel) hNull p hp x₀ →
        supportRadius d hK hNet x ≤ supportRadius d hK hNet x₀+ofBase ε := by
  let hMeas := measurableSet_cutMeasureSupport d μ hBorel
  let R (x : X) := supportRadius d hK hNet x
  have hR₀ : 0 ≤ R x₀ := by
    have hK' := hK
    obtain ⟨z,hz⟩ := hK'
    exact (d.nonnegative _ _).trans ((supportRadius_isLUB d hK hNet x₀).1 ⟨z,hz,rfl⟩)
  obtain ⟨s,hs,hsε⟩ := UniformSimpleApproximation.exists_rational_half hε
  obtain ⟨r,hr,hrs⟩ := UniformSimpleApproximation.exists_rational_half hs
  obtain ⟨k,hk,hkr⟩ := UniformSimpleApproximation.exists_rational_half hr
  obtain ⟨l,u,hl,hu,hlu⟩ := (R x₀).bracket hr
  have huR := le_ofBase_of_not_lower hu
  have hu0 : 0 ≤ u := ofBase_le_iff.mp (hR₀.trans huR)
  let a := u+r
  have ha : 0 < a := add_pos_of_nonneg_of_pos hu0 hr
  have haR : R x₀ ≤ ofBase a := huR.trans (ofBase_le_iff.mpr (le_add_of_nonneg_right hr.le))
  have huR' : ofBase u ≤ R x₀+ofBase r := by
    have h : u ≤ r+l := by
      have H := add_lt_add_right hlu l
      simpa only [_root_.add_comm l,sub_add_cancel] using H.le
    exact (ofBase_le_iff.mpr (h.trans_eq (add_comm _ _))).trans
      ((ofBase_add _ _).trans_le (BracketedReal.add_le_add (ofBase_le_of_lower hl) (BracketedReal.le_refl _)))
  have hb : (ofBase (a+r) : C)+(ofBase k+ofBase k) ≤ R x₀+ofBase ε := by
    rw [← ofBase_add,hkr,show a+r = (u+r)+r from rfl,ofBase_add,ofBase_add]
    have h := BracketedReal.add_le_add
      (BracketedReal.add_le_add (BracketedReal.add_le_add huR' (BracketedReal.le_refl (ofBase r)))
        (BracketedReal.le_refl (ofBase r))) (BracketedReal.le_refl (ofBase r))
    exact h.trans_eq (by rw [← hsε,← hrs,ofBase_add,ofBase_add]; ring)
  obtain ⟨L,hL,hNear⟩ := hNet k hk
  obtain ⟨w,hw,hLmass⟩ := chebyshev_positiveNetMass em μ d hBorel hk L hL
  obtain ⟨N,hN⟩ := realPower_eventually_compare ha hw hr
  refine ⟨N,fun p hp hpN x hx => ?_⟩
  have hUpper := chebyshev_powerObjective_upper em μ hProb d hK hNet hMeas hNull p hp x₀ haR
  intro r₀ hq
  obtain ⟨t,hqt,ht⟩ := (R x).rounded hq
  rcases (R x₀+ofBase ε).located hqt with h | h
  · exact h
  have hrt : R x₀+ofBase ε ≤ ofBase t := le_ofBase_of_not_lower h
  obtain ⟨y,hy,hyx⟩ := (supportRadius_lower_iff d hK hNet x t).mp ht
  obtain ⟨z,hz,hyz⟩ := hNear y hy
  let E := cutRationalOpenBall d z k
  let hE := hBorel E (isCutOpenIn_cutRationalOpenBall d univ z k)
  have hMassE : ofBase w ≤ μ.value E hE := hLmass z hz
  have hEball (v : X) (hv : v ∈ E) : d.dist v z ≤ ofBase k := by
    obtain ⟨b,hb,hd⟩ := hv
    exact (d.symmetric v z).trans_le (hd.trans (ofBase_le_iff.mpr hb.le))
  have hFar (v : X) (hv : v ∈ E) : ofBase (a+r) ≤ d.dist x v := by
    have hzy : d.dist z y ≤ ofBase k := (d.symmetric z y).trans_le hyz
    have hvy : d.dist v y ≤ ofBase k+ofBase k := (d.triangle v z y).trans
      (BracketedReal.add_le_add (hEball v hv) hzy)
    exact le_of_add_le_add_right ((hb.trans (hrt.trans (ofBase_le_of_lower hyx))).trans
      ((d.triangle x v y).trans (BracketedReal.add_le_add (BracketedReal.le_refl _) hvy)))
  have hLower := chebyshev_powerObjective_lower em μ d hK hNet hMeas hNull p hp x E hE hFar
  apply (hN hp hpN).elim
  rw [mul_comm (ofBase w)]
  exact (mul_le_mul_of_nonneg_left hMassE (cutNonnegativePower_nonneg p hp _)).trans (hLower.trans (hx.trans hUpper))


end PhiMeans.ChoiceFree.PHI1
