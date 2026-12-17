module

public import PHI1Paper.CenteredRadial

@[expose] public section

/-! # Localization from the actual centred increment moment

The core is one canonical metric ball. Its membership is used only through
relational indicators and propositional case splits. The tail integral is
the actual finite lower integral; no L1 representation is an input.
-/
namespace PhiMeans.ChoiceFree.PHI1
open Set BracketedReal ExtendedCutIntegral PHI1ACFree.CompactAnalysis
set_option autoImplicit false
universe u v
local notation "C" => CutReal
local notation "Q" => ConstructiveRational
local notation "q" => (ofBase : Q → C)
private local instance (priority := 2000) : IsOrderedRing Q :=
  BracketedReal.orderedRingOfStrictLinearOrder
private local instance (priority := 2000) : NoMaxOrder Q :=
  ⟨fun a => ⟨a+1,lt_add_of_pos_right a ConstructiveRational.zero_lt_fraction_one⟩⟩
private local instance : IsOrderedRing C := FiniteMeasurablePartition.cutOrderedRing

private theorem one_pos : HasPositiveLowerBound (1 : C) :=
  ofBase_hasPositiveLowerBound ConstructiveRational.zero_lt_fraction_one

private theorem q_sub (a b : Q) : q (a-b) = q a-q b := by
  rw [sub_eq_add_neg,ofBase_add,ofBase_neg,sub_eq_add_neg]

private theorem exists_integer_upper (a : C) : ∃ n : ℕ, a ≤ q ((n+1 : ℕ) : Q) := by
  obtain ⟨b,_,hab⟩ := UniformSimpleApproximation.exists_pos_ofBase_ge a
  obtain ⟨n,hn⟩ := Archimedean.arch b ConstructiveRational.zero_lt_fraction_one
  change b ≤ n • (1 : Q) at hn
  refine ⟨n,hab.trans (ofBase_le_iff.mpr ?_)⟩
  calc
    b ≤ (n : Q) := by simpa only [nsmul_one] using hn
    _ ≤ ((n+1 : ℕ) : Q) := by
      rw [Nat.cast_succ]
      exact le_add_of_nonneg_right ConstructiveRational.zero_lt_fraction_one.le

private theorem integer_nonnegative (n : ℕ) : (0 : C) ≤ q (n : Q) := by
  apply ofBase_le_iff.mpr
  induction n with
  | zero => exact le_rfl
  | succ n ih =>
    rw [Nat.cast_succ]
    exact _root_.add_nonneg ih ConstructiveRational.zero_lt_fraction_one.le

variable {X : Type u} [MeasurableSpace X]

/-- A finite nonnegative integral has a core with positive inlier slope
minus tail integral. Only one existential core is used. -/
theorem finiteTail_exists_positiveSlope (em : ∀ P : Prop, P ∨ ¬ P)
    (μ : CutMeasure X) (hProb : μ.total = 1)
    {H : X → C} (hH : ∀ y, 0 ≤ H y) (hmH : HasMeasurableCutLowerRays H)
    (hFH : HasFiniteValue μ H) (K : ℕ → Set X) (hK : ∀ n, MeasurableSet (K n))
    (hMono : ∀ ⦃i j : ℕ⦄, i ≤ j → K i ⊆ K j) (hExhaust : (⋃ n, K n) = univ)
    {a : C} (ha : HasPositiveLowerBound a) :
    ∃ n : ℕ, HasPositiveLowerBound (a*μ.value (K n) (hK n) -
      finiteValue em μ (cutRelationalRestrict em (K n)ᶜ (hK n).compl H)
        (fun y => (finiteRestrict_nonnegative_le em hH (K n)ᶜ (hK n).compl y).1)
        (finiteRestrict_finite em μ hH hFH (K n)ᶜ (hK n).compl)) := by
  have ha0 := ha.nonneg
  obtain ⟨α,hα,hLower⟩ := ha
  have hαa := ofBase_le_of_lower hLower
  let half : Q := natReciprocal 1
  let quarter : Q := natReciprocal 3
  let small : Q := α*quarter
  have hSmall : 0 < small := mul_pos hα (natReciprocal_pos 3)
  obtain ⟨N,hN⟩ := finiteTail_small_of_exhaustion em μ hH hmH hFH K hK hMono hExhaust hSmall
  obtain ⟨J,hJ⟩ := μ.eventually_complement_le_of_exhaustion_of_excludedMiddle
    em K hK hMono hExhaust (natReciprocal_pos 1)
  let n := max N J
  let p := μ.value (K n) (hK n)
  let b := finiteValue em μ (cutRelationalRestrict em (K n)ᶜ (hK n).compl H)
    (fun y => (finiteRestrict_nonnegative_le em hH (K n)ᶜ (hK n).compl y).1)
    (finiteRestrict_finite em μ hH hFH (K n)ᶜ (hK n).compl)
  have hb : b ≤ q small := hN n (le_max_left _ _)
  have hComp : μ.value (K n)ᶜ (hK n).compl ≤ q half := hJ n (le_max_right _ _)
  have hMass := μ.value_add_compl (hK n) (fun y => em (y ∈ K n))
  have hp : q half ≤ p := calc
    _ = (1 : C)-q half := by
      change q half = q 1-q half
      rw [← q_sub,show 1-half = half by decide]
    _ ≤ (1 : C)-μ.value (K n)ᶜ (hK n).compl := sub_le_sub_left hComp _
    _ = p := by rw [← hProb,← hMass,add_sub_cancel_right]
  have hProd : q α*q half ≤ a*p := calc
    _ ≤ a*q half := mul_le_mul_of_nonneg_right hαa (ofBase_le_iff.mpr (natReciprocal_pos 1).le)
    _ ≤ a*p := mul_le_mul_of_nonneg_left hp ha0
  refine ⟨n,(ofBase_hasPositiveLowerBound hSmall).mono ?_⟩
  calc
    q small = q α*q half-q small := by
      unfold small
      rw [← ofBase_mul,← q_sub,← mul_sub,show half-quarter = quarter by decide]
    _ ≤ a*p-b := sub_le_sub hProd hb

/-- Exact pointwise coercivity with a relational inlier indicator. -/
theorem centeredIntegrand_lower_of_core (em : ∀ P : Prop, P ∨ ¬ P)
    (d : DistanceData C X) {φ : C → C} (hφ : AdmissibleLoss φ)
    (z : X) (E : Set X) (hE : MeasurableSet E) {H : X → C}
    {a B D : C} (ha : 0 ≤ a) (haφ : a ≤ φ 1) (hD : 0 ≤ D)
    (hCore : ∀ y ∈ E, d.dist z y ≤ B) (hCost : φ B ≤ D)
    (hInc : ∀ y, φ (d.dist z y+1)-φ (d.dist z y) ≤ H y)
    (x : X) (hFar : 1 ≤ d.dist x z-B) (y : X) :
    cutRelationalRestrict em E hE (fun _ : X => a*(d.dist x z-B)) y-D-
      d.dist x z*cutRelationalRestrict em Eᶜ hE.compl H y ≤ centeredIntegrand d φ z x y := by
  rcases em (y ∈ E) with hy | hy
  · rw [cutRelationalRestrict_mem em E hE _ hy,
      cutRelationalRestrict_not_mem em Eᶜ hE.compl H (fun h => h hy),mul_zero,sub_zero]
    have hLower := cutRadialLoss_inlier_le_of_far_center d hφ.convex hφ.zero ha haφ
      (I := E) (z := z) (x := x) hCore hFar (le_rfl : d.dist x z ≤ d.dist x z) hy
    have hUpper := (hφ.monotone em _ _ (d.nonnegative z y) (hCore y hy)).trans hCost
    exact sub_le_sub hLower hUpper
  · rw [cutRelationalRestrict_not_mem em E hE _ hy,
      cutRelationalRestrict_mem em Eᶜ hE.compl H hy,zero_sub]
    calc
      -D-d.dist x z*H y ≤ -(d.dist x z*H y) := by
        rw [show -D-d.dist x z*H y = -(d.dist x z*H y)+(-D) by ring]
        exact add_le_of_nonpos_right (neg_nonpos.mpr hD)
      _ ≤ -(d.dist x z*(φ (d.dist z y+1)-φ (d.dist z y))) :=
        neg_le_neg (mul_le_mul_of_nonneg_left (hInc y) (d.nonnegative x z))
      _ ≤ centeredIntegrand d φ z x y := centeredIntegrand_lower_unit em d hφ z x y

/-- The finite integral of a relational constant restriction is exactly
the constant times the event mass. -/
theorem finiteValue_relationalConst (em : ∀ P : Prop, P ∨ ¬ P)
    (μ : CutMeasure X) (E : Set X) (hE : MeasurableSet E) {c : C} (hc : 0 ≤ c) :
    ∃ hFin : HasFiniteValue μ (cutRelationalRestrict em E hE (fun _ : X => c)),
      finiteValue em μ (cutRelationalRestrict em E hE (fun _ : X => c))
        (fun y => (finiteRestrict_nonnegative_le em (fun _ => hc) E hE y).1) hFin = c*μ.value E hE := by
  let S := CutSimpleFunction.relationalIndicator em E hE c
  have hEq (y : X) : cutRelationalRestrict em E hE (fun _ : X => c) y = S.toFun y := by
    rcases em (y ∈ E) with hy | hy
    · rw [cutRelationalRestrict_mem em E hE _ hy,CutSimpleFunction.relationalIndicator_mem em E hE c hy]
    · rw [cutRelationalRestrict_not_mem em E hE _ hy,CutSimpleFunction.relationalIndicator_not_mem em E hE c hy]
  have hS (y : X) : 0 ≤ S.toFun y := (hEq y) ▸
    (finiteRestrict_nonnegative_le em (fun _ => hc) E hE y).1
  let hFin := hasFiniteValue_mono μ (simple_hasFiniteValue μ S) (fun y => (hEq y).le)
  refine ⟨hFin,?_⟩
  rw [finiteValue_congr em μ _ hS hFin (simple_hasFiniteValue μ S) hEq,
    finiteValue_simple em μ S hS]
  exact CutSimpleFunction.relationalIndicator_integral em μ E hE c

/-- Population sublevels of every centred objective fit in one integer
ball. Properness and sampling assumptions are unnecessary here. -/
theorem centered_populationSublevels_bounded (em : ∀ P : Prop, P ∨ ¬ P)
    (μ : CutMeasure X) (hProb : μ.total = 1) (d : DistanceData C X)
    (hBorel : BorelCompatible d) (Ψ : Set (C → C)) (hne : Ψ.Nonempty)
    (hΨ : ∀ φ ∈ Ψ, AdmissibleLoss φ) (hCompact : HasLossOpenSubcovers.{u} Ψ) (z : X)
    (hMoment : HasCenteredMoment em μ d Ψ hne hΨ hCompact z) (M : C) :
    ∃ R : ℕ, ∀ φ : Ψ, ∀ x, centeredObjective em μ d Ψ hne hΨ hCompact z hMoment φ x ≤ M →
      x ∈ cutIntegerClosedBall d z R := by
  let H (y : X) := centeredEnvelope em Ψ hne hΨ hCompact 1 (d.dist z y) one_pos.nonneg (d.nonnegative z y)
  have hH (y : X) : 0 ≤ H y := centeredEnvelope_nonnegative em Ψ hne hΨ hCompact 1 _ one_pos.nonneg (d.nonnegative z y)
  have hmH : HasMeasurableCutLowerRays H := centeredEnvelope_radial_measurable em d hBorel Ψ hne hΨ hCompact z 1 one_pos.nonneg
  have hFH : HasFiniteValue μ H := hMoment 1 one_pos
  let K := cutIntegerClosedBall d z
  have hBK : CutBorelMeasurable d := fun U hU => hBorel U (by
    intro x hx
    obtain ⟨r,hr,h⟩ := hU x trivial hx
    exact ⟨r,hr,fun y hy => h y trivial hy⟩)
  have hK (n : ℕ) : MeasurableSet (K n) := measurableSet_cutIntegerClosedBall_of_borel d em hBK z n
  obtain ⟨a,ha,haΨ⟩ := lossCompact_nondegenerate Ψ hΨ hCompact
  obtain ⟨n,hSlope⟩ := finiteTail_exists_positiveSlope em μ hProb hH hmH hFH K hK
    (fun _ _ hij => cutIntegerClosedBall_monotone d z hij) (iUnion_cutIntegerClosedBall d z) ha
  let E := K n
  let B := q ((n+1 : ℕ) : Q)
  let W := cutRelationalRestrict em Eᶜ (hK n).compl H
  have hW (y : X) : 0 ≤ W y := (finiteRestrict_nonnegative_le em hH Eᶜ (hK n).compl y).1
  have hmW : HasMeasurableCutLowerRays W := hmH.restrict em Eᶜ (hK n).compl
  let hFW := finiteRestrict_finite em μ hH hFH Eᶜ (hK n).compl
  let w := finiteValue em μ W hW hFW
  let p := μ.value E (hK n)
  obtain ⟨D,hD,hDΨ⟩ := compactLoss_evaluation_bound Ψ hCompact B (integer_nonnegative (n+1))
  let radius := cutRadialSublevelRadius (a*p-w) hSlope B (M+D+B*w)
  obtain ⟨R,hR⟩ := exists_integer_upper radius
  refine ⟨R,fun φ x hx => ?_⟩
  have hBound : d.dist x z ≤ radius := by
    apply le_cutSoftScoreRadius ha.nonneg (d.nonnegative x z) hSlope hx ?_ le_rfl
    intro S hSB hSx
    have hFar : 1 ≤ d.dist x z-B := hSB.trans (sub_le_sub_right hSx B)
    have hs : HasPositiveLowerBound (d.dist x z) := one_pos.mono
      (hFar.trans (sub_le_self _ (integer_nonnegative (n+1))))
    exact signedValue_lower_of_inlierTailScore em μ hProb
      (centeredIntegrand_measurable em d hBorel (hΨ φ.val φ.property) z x)
      (centered_finiteEverywhere em μ d Ψ hne hΨ hCompact z hMoment φ x)
      hW hmW hFW E (hK n) (mul_nonneg ha.nonneg (one_pos.nonneg.trans hFar)) hD hs
      (centeredIntegrand_lower_of_core em d (hΨ φ.val φ.property) z E (hK n)
        ha.nonneg (haΨ φ.val φ.property) hD (fun _ hy => hy) (hDΨ φ)
        (fun y => (centeredEnvelope_spec em Ψ hne hΨ hCompact 1 _ one_pos.nonneg (d.nonnegative z y)).1 φ.val φ.property)
        x hFar)
  change d.dist z x ≤ q ((R+1 : ℕ) : Q)
  rw [d.symmetric z x]
  exact hBound.trans hR

/-- Population minimizers are nonempty and compact under the centred
moment alone. No ordinary loss moment or sampling law is assumed. -/
theorem centered_populationMin_nonempty_compact (em : ∀ P : Prop, P ∨ ¬ P)
    (μ : CutMeasure X) (hProb : μ.total = 1) (d : DistanceData C X)
    (hBorel : BorelCompatible d) (hProper : ProperMetric d)
    (Ψ : Set (C → C)) (hne : Ψ.Nonempty)
    (hΨ : ∀ φ ∈ Ψ, AdmissibleLoss φ) (hCompact : HasLossOpenSubcovers.{u} Ψ) (z : X)
    (hMoment : HasCenteredMoment em μ d Ψ hne hΨ hCompact z) (φ : Ψ) :
    let F := centeredObjective em μ d Ψ hne hΨ hCompact z hMoment φ
    (cutArgminSet F univ).Nonempty ∧ HasFiniteCutOpenSubcovers.{u,u} d (cutArgminSet F univ) := by
  let F := centeredObjective em μ d Ψ hne hΨ hCompact z hMoment φ
  obtain ⟨R,hR⟩ := centered_populationSublevels_bounded em μ hProb d hBorel Ψ hne hΨ hCompact z hMoment 0
  have hz : F z = 0 := centeredObjective_anchor_zero em μ d Ψ hne hΨ hCompact z hMoment φ
  let B := q ((R+1 : ℕ) : Q)+1
  have hB : HasPositiveLowerBound B := one_pos.mono (le_add_of_nonneg_left (integer_nonnegative (R+1)))
  have hMod := centeredObjective_uniformScalarModulus em μ hProb d hBorel Ψ hne hΨ hCompact z hMoment
    φ B hB (K := cutIntegerClosedBall d z R)
    (fun x hx => hx.trans (le_add_of_nonneg_right one_pos.nonneg))
  exact cutArgminSet_univ_nonempty_compact_of_sublevelTrap_of_em d (hProper z R) hMod em z
    (hR φ z hz.le) (fun x hx => hR φ x (hx.trans_eq hz))

variable {Ω : Type v} [MeasurableSpace Ω]

/-- One deterministic integer ball contains every population sublevel
and every eventual empirical sublevel, simultaneously over the whole
compact loss family. The two scalar laws are for the core indicator and
the actual integrable unit-increment tail. -/
theorem centered_commonSublevels (em : ∀ P : Prop, P ∨ ¬ P)
    (μ : CutMeasure X) (ν : CutMeasure Ω) (hProb : μ.total = 1)
    (d : DistanceData C X) (hBorel : BorelCompatible d)
    (Ψ : Set (C → C)) (hne : Ψ.Nonempty)
    (hΨ : ∀ φ ∈ Ψ, AdmissibleLoss φ) (hCompact : HasLossOpenSubcovers.{u} Ψ) (z : X)
    (hMoment : HasCenteredMoment em μ d Ψ hne hΨ hCompact z) (M : C)
    (T : ℕ → Ω → X) (hT : ∀ i, Measurable (T i))
    (hMap : ∀ i, ν.map (T i) (hT i) = μ)
    (hind : ∀ i j, i ≠ j → CutEventIndependent ν (hT i) (hT j)) :
    ∃ R : ℕ,
      (∀ φ : Ψ, ∀ x, centeredObjective em μ d Ψ hne hΨ hCompact z hMoment φ x ≤ M →
        x ∈ cutIntegerClosedBall d z R) ∧
      ∃ E : Set Ω, ∃ hE : MeasurableSet E, ν.value E hE = 0 ∧
        ∀ ω ∉ E, ∃ N : ℕ, ∀ n ≥ N, 0 < n ∧
          ∀ φ : Ψ, ∀ x,
            cutAverage (fun i => centeredIntegrand d φ.val z x (T i ω)) n ≤ M →
              x ∈ cutIntegerClosedBall d z R := by
  let H (y : X) := centeredEnvelope em Ψ hne hΨ hCompact 1 (d.dist z y) one_pos.nonneg (d.nonnegative z y)
  have hH (y : X) : 0 ≤ H y := centeredEnvelope_nonnegative em Ψ hne hΨ hCompact 1 _ one_pos.nonneg (d.nonnegative z y)
  have hmH : HasMeasurableCutLowerRays H := centeredEnvelope_radial_measurable em d hBorel Ψ hne hΨ hCompact z 1 one_pos.nonneg
  have hFH : HasFiniteValue μ H := hMoment 1 one_pos
  let K := cutIntegerClosedBall d z
  have hBK : CutBorelMeasurable d := fun U hU => hBorel U (by
    intro x hx
    obtain ⟨r,hr,h⟩ := hU x trivial hx
    exact ⟨r,hr,fun y hy => h y trivial hy⟩)
  have hK (n : ℕ) : MeasurableSet (K n) := measurableSet_cutIntegerClosedBall_of_borel d em hBK z n
  obtain ⟨a,ha,haΨ⟩ := lossCompact_nondegenerate Ψ hΨ hCompact
  obtain ⟨j,hSlope⟩ := finiteTail_exists_positiveSlope em μ hProb hH hmH hFH K hK
    (fun _ _ hij => cutIntegerClosedBall_monotone d z hij) (iUnion_cutIntegerClosedBall d z) ha
  let I := K j
  let B := q ((j+1 : ℕ) : Q)
  let χ := cutRelationalRestrict em I (hK j) (fun _ : X => (1 : C))
  let W := cutRelationalRestrict em Iᶜ (hK j).compl H
  have hχ (y : X) : 0 ≤ χ y := (finiteRestrict_nonnegative_le em (fun _ : X => one_pos.nonneg) I (hK j) y).1
  have hmχ : HasMeasurableCutLowerRays χ := (HasMeasurableCutLowerRays.const em 1).restrict em I (hK j)
  obtain ⟨hFχ,hIχ⟩ := finiteValue_relationalConst em μ I (hK j) one_pos.nonneg
  rw [one_mul] at hIχ
  have hW (y : X) : 0 ≤ W y := (finiteRestrict_nonnegative_le em hH Iᶜ (hK j).compl y).1
  have hmW : HasMeasurableCutLowerRays W := hmH.restrict em Iᶜ (hK j).compl
  let hFW := finiteRestrict_finite em μ hH hFH Iᶜ (hK j).compl
  let w := finiteValue em μ W hW hFW
  let p := μ.value I (hK j)
  obtain ⟨D,hD,hDΨ⟩ := compactLoss_evaluation_bound Ψ hCompact B (integer_nonnegative (j+1))
  obtain ⟨Eχ,hEχ,h0χ,hLawχ⟩ := cutAverage_almostSure_converges_of_pairwiseIndependent_finiteValue
    ν hχ hmχ hFχ hProb T hT hMap hind em
  have hLawχ' : ∀ ω ∉ Eχ, CutConvergesTo (cutAverage (fun i => χ (T i ω))) p := by
    intro ω hω
    change finiteValue em μ χ hχ hFχ = p at hIχ
    rw [← hIχ]
    exact hLawχ ω hω
  obtain ⟨EW,hEW,h0W,hLawW⟩ := cutAverage_almostSure_converges_of_pairwiseIndependent_finiteValue
    ν hW hmW hFW hProb T hT hMap hind em
  let E := Eχ ∪ EW
  have hE : MeasurableSet E := measurableSet_union hEχ hEW
  have h0E : ν.value E hE = 0 := MeasureUniqueness.value_union_zero_of_em em ν hEχ hEW h0χ h0W
  have hLower : ∀ φ : Ψ, φ ∈ (univ : Set Ψ) → ∀ x : X, 1 ≤ d.dist x z-B → ∀ y : X,
      a*(d.dist x z-B)*χ y-D-d.dist x z*W y ≤ centeredIntegrand d φ.val z x y := by
    intro φ _ x hx y
    have H' := centeredIntegrand_lower_of_core em d (hΨ φ.val φ.property) z I (hK j)
      ha.nonneg (haΨ φ.val φ.property) hD (fun _ hy => hy) (hDΨ φ)
      (fun y => (centeredEnvelope_spec em Ψ hne hΨ hCompact 1 _ one_pos.nonneg (d.nonnegative z y)).1 φ.val φ.property)
      x hx y
    simpa only [χ,W,H,B,cutRelationalRestrict,one_mul] using H'
  obtain ⟨radius,hRadius⟩ := cutSoftScoreSublevels_eventually_bounded_on_outcomes d z
    ha.nonneg hSlope hLower T Eᶜ
    (fun ω hω => hLawχ' ω (fun h => hω (Or.inl h)))
    (fun ω hω => hLawW ω (fun h => hω (Or.inr h))) M
  obtain ⟨S,hS⟩ := exists_integer_upper radius
  obtain ⟨R,hR⟩ := centered_populationSublevels_bounded em μ hProb d hBorel Ψ hne hΨ hCompact z hMoment M
  refine ⟨max R S,?_,E,hE,h0E,fun ω hω => ?_⟩
  · intro φ x hx
    exact cutIntegerClosedBall_monotone d z (le_max_left R S) (hR φ x hx)
  · obtain ⟨N,hN⟩ := hRadius ω hω
    refine ⟨max 1 N,fun n hn => ⟨(le_max_left 1 N).trans hn,fun φ x hx => ?_⟩⟩
    apply cutIntegerClosedBall_monotone d z (le_max_right R S)
    change d.dist z x ≤ q ((S+1 : ℕ) : Q)
    rw [d.symmetric z x]
    exact (hN n ((le_max_right 1 N).trans hn) φ trivial x hx).trans hS

end PhiMeans.ChoiceFree.PHI1
