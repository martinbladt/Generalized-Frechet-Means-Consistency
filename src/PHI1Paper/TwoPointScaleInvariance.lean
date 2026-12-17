module

public import PHI1Paper.TwoPointInterval
public import PHI1Paper.Native.ChoiceFreeCutNonnegativePower
public import PHI1Paper.AdmissibleLoss
public import PHI1Paper.Native.ChoiceFreeCutScalePower
public import PHI1Paper.RightSecantExtremum

@[expose] public section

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

private theorem scaleOnePositive : HasPositiveLowerBound (1 : C) :=
  ofBase_hasPositiveLowerBound ConstructiveRational.zero_lt_fraction_one

private theorem secant_nonnegative {φ : C → C} (hφ : AdmissibleLoss φ)
    (em : ∀ P : Prop, P ∨ ¬ P) {a b : C} (ha : 0 ≤ a)
    (h : HasPositiveLowerBound (b-a)) : 0 ≤ cutSecantSlope φ a b h := by
  apply le_of_cut_mul_le_mul_right h
  rw [zero_mul,cutSecantSlope_mul]
  exact sub_nonneg.mpr (hφ.monotone em a b ha (sub_nonneg.mp h.nonneg))

private theorem unitStepPositive (x : C) : HasPositiveLowerBound (x+1-x) := by
  rw [show x+1-x=(1 : C) by ring]
  exact scaleOnePositive

private theorem leftSecant_le_unitRight {φ : C → C} (hφ : AdmissibleLoss φ)
    {x : C} {s : C} (hs : s ∈ cutLeftSecantSlopes φ x) :
    s ≤ cutSecantSlope φ x (x+1) (unitStepPositive x) := by
  obtain ⟨a,ha,hax,rfl⟩ := hs
  have hax' : a ≤ x := sub_nonneg.mp hax.nonneg
  have hxx : x ≤ x+1 := le_add_of_nonneg_right scaleOnePositive.nonneg
  have hab : HasPositiveLowerBound (x+1-a) := hax.mono (sub_le_sub_right hxx a)
  exact (hφ.convex.hasMonotoneCutSecants.right a x (x+1) ha hxx hax hab).trans
    (hφ.convex.hasMonotoneCutSecants.left a x (x+1) ha hax' hab (unitStepPositive x))

theorem leftCandidates_bounded (em : ∀ P : Prop, P ∨ ¬ P)
    {φ : C → C} (hφ : AdmissibleLoss φ) (x : C) :
    ∃ B : C, ∀ s : C, (s = 0 ∨ s ∈ cutLeftSecantSlopes φ (posPart x)) → s ≤ B := by
  refine ⟨cutSecantSlope φ (posPart x) (posPart x+1) (unitStepPositive _),?_⟩
  rintro s (rfl | hs)
  · exact secant_nonnegative hφ em (posPart_nonneg x) (unitStepPositive _)
  · exact leftSecant_le_unitRight hφ hs

/-- Total left extremum; the zero seed only matters outside the positive ray. -/
def lossLeftSecant (em : ∀ P : Prop, P ∨ ¬ P) (φ : C → C) (hφ : AdmissibleLoss φ)
    (x : C) : C :=
  cutSupOfBoundedEM em (fun s => s = 0 ∨ s ∈ cutLeftSecantSlopes φ (posPart x))
    ⟨0,Or.inl rfl⟩ (leftCandidates_bounded em hφ x)

theorem lossLeftSecant_isLUB (em : ∀ P : Prop, P ∨ ¬ P) {φ : C → C}
    (hφ : AdmissibleLoss φ) (x : C) (hx : HasPositiveLowerBound x) :
    IsLUB (cutLeftSecantSlopes φ x) (lossLeftSecant em φ hφ x) := by
  have H := cutSupOfBoundedEM_spec em (fun s => s = 0 ∨ s ∈ cutLeftSecantSlopes φ (posPart x))
    ⟨0,Or.inl rfl⟩ (leftCandidates_bounded em hφ x)
  have he := posPart_of_nonneg hx.nonneg
  have h0x : HasPositiveLowerBound (x-0) := by rwa [sub_zero]
  have h0 : cutSecantSlope φ 0 x h0x ∈ cutLeftSecantSlopes φ x := ⟨0,le_rfl,h0x,rfl⟩
  constructor
  · intro s hs
    apply H.1 s
    right
    simpa only [he] using hs
  · intro B hB
    apply H.2 B
    intro s hs
    rcases hs with hs | hs
    · rw [hs]
      exact (secant_nonnegative hφ em le_rfl h0x).trans (hB h0)
    · apply hB
      rwa [he] at hs

/-- Total right extremum from the already constructed monotone right derivative. -/
def lossRightSecant (em : ∀ P : Prop, P ∨ ¬ P) (φ : C → C) (hφ : AdmissibleLoss φ)
    (x : C) : C :=
  cutRightDerivativeOfMonotone em φ (hφ.monotone em) (posPart x) (posPart_nonneg x)

theorem lossRightSecant_isGLB (em : ∀ P : Prop, P ∨ ¬ P) {φ : C → C}
    (hφ : AdmissibleLoss φ) (x : C) (hx : HasPositiveLowerBound x) :
    IsGLB (cutRightSecantSlopes φ x) (lossRightSecant em φ hφ x) := by
  have H := cutRightDerivative_isGLB em (hφ.monotone em) (posPart x) (posPart_nonneg x)
  change IsGLB (cutRightSecantSlopes φ x) (cutRightDerivativeOfMonotone em φ
    (hφ.monotone em) (posPart x) (posPart_nonneg x))
  have hS : cutRightSecantSlopes φ (posPart x) = cutRightSecantSlopes φ x :=
    congrArg (cutRightSecantSlopes φ) (posPart_of_nonneg hx.nonneg)
  exact hS ▸ H

/-- Scale rigidity from the printed admissibility assumptions alone. -/
theorem admissibleLoss_scaleInvariant_iff_power (em : ∀ P : Prop, P ∨ ¬ P)
    {φ : C → C} (hφ : AdmissibleLoss φ) :
    IsCutIntervalScaleInvariant φ ↔
      ∃ p : C, 1 ≤ p ∧ ∀ x : PositiveCut, φ x.1 = φ 1 * (cutPower x p).1 := by
  have hpos (x : PositiveCut) : HasPositiveLowerBound (φ x.1) := by
    have H := hφ.strictlyIncreasing 0 x.1 le_rfl (by simpa only [sub_zero] using x.2)
    simpa only [hφ.zero,sub_zero] using H
  exact cutIntervalScaleInvariant_iff_power_of_secantExtrema hφ.zero hpos hφ.convex
    (lossLeftSecant_isLUB em hφ) (lossRightSecant_isGLB em hφ)

/-- Actual lower-integral minimizers agree with the scalar split relation. -/
theorem twoPointInterval_mem_iff_location (em : ∀ P : Prop, P ∨ ¬ P)
    (L a : PositiveCut) (hb : HasPositiveLowerBound (1-a.1)) (φ : C → C)
    (hφ : ∀ t, 0 ≤ t → 0 ≤ φ t) (x : TwoPointInterval L.1) :
    x ∈ radialMinimizers (twoPointIntervalMeasure em L a hb) (twoPointIntervalMetric L.1) φ ↔
      IsCutTwoPointLocation φ a.1 x.1 (L.1-x.1) := by
  have hSum : x.1+(L.1-x.1)=L.1 := by ring
  constructor
  · intro h t ht htL
    have H := h (⟨t,ht,hSum ▸ htL⟩ : TwoPointInterval L.1)
    erw [twoPointInterval_objective em L a hb _ hφ x,
      twoPointInterval_objective em L a hb _ hφ (⟨t,ht,hSum ▸ htL⟩ : TwoPointInterval L.1)] at H
    rw [hSum]
    exact H
  · intro h y
    rw [twoPointInterval_objective em L a hb _ hφ,twoPointInterval_objective em L a hb _ hφ]
    have H := h y.1 y.2.1 (hSum.symm ▸ y.2.2)
    rwa [hSum] at H

/-- The article's actual normalized mean set A_phi(w,L). -/
def normalizedTwoPointMeanSet (em : ∀ P : Prop, P ∨ ¬ P) (L a : PositiveCut)
    (hb : HasPositiveLowerBound (1-a.1)) (φ : C → C) : Set C :=
  {u | ∃ x : TwoPointInterval L.1,
    x ∈ radialMinimizers (twoPointIntervalMeasure em L a hb) (twoPointIntervalMetric L.1) φ ∧
      u = cutRatio x.1 L.1 L.2}

private theorem ratio_eq_of_mul_eq {u x L : C} (hL : HasPositiveLowerBound L)
    (h : u*L=x) : u = cutRatio x L hL := by
  have he := h.trans (cutRatio_mul_cancel x L hL).symm
  exact BracketedReal.le_antisymm (le_of_cut_mul_le_mul_right hL he.le)
    (le_of_cut_mul_le_mul_right hL he.ge)

theorem normalizedTwoPointMeanSet_mem_iff (em : ∀ P : Prop, P ∨ ¬ P)
    (L a : PositiveCut) (hb : HasPositiveLowerBound (1-a.1)) (φ : C → C)
    (hφ : ∀ t, 0 ≤ t → 0 ≤ φ t) (u : C) :
    u ∈ normalizedTwoPointMeanSet em L a hb φ ↔
      0 ≤ u ∧ u ≤ 1 ∧ IsCutTwoPointLocation φ a.1 (L.1*u) (L.1*(1-u)) := by
  constructor
  · rintro ⟨x,hx,rfl⟩
    let v := cutRatio x.1 L.1 L.2
    have hv : v*L.1 = x.1 := cutRatio_mul_cancel _ _ L.2
    have hv0 : 0 ≤ v := by
      apply le_of_cut_mul_le_mul_right L.2
      rw [zero_mul,hv]
      exact x.2.1
    have hv1 : v ≤ 1 := by
      apply le_of_cut_mul_le_mul_right L.2
      rw [one_mul,hv]
      exact x.2.2
    have hL : L.1*v=x.1 := (mul_comm _ _).trans hv
    have hc : L.1*(1-v)=L.1-x.1 := by rw [mul_sub,mul_one,hL]
    change 0 ≤ v ∧ v ≤ 1 ∧ IsCutTwoPointLocation φ a.1 (L.1*v) (L.1*(1-v))
    refine ⟨hv0,hv1,?_⟩
    rw [hL,hc]
    exact (twoPointInterval_mem_iff_location em L a hb φ hφ x).mp hx
  · rintro ⟨hu0,hu1,hu⟩
    have h0 : 0 ≤ L.1*u := mul_nonneg L.2.nonneg hu0
    have h1 : L.1*u ≤ L.1 := (cut_mul_le_mul_left hu1 L.2.nonneg).trans_eq (mul_one _)
    let x : TwoPointInterval L.1 := ⟨L.1*u,h0,h1⟩
    refine ⟨x,?_,ratio_eq_of_mul_eq L.2 (show u*L.1 = x.1 from mul_comm u L.1)⟩
    apply (twoPointInterval_mem_iff_location em L a hb φ hφ x).mpr
    change IsCutTwoPointLocation φ a.1 (L.1*u) (L.1-L.1*u)
    have he : L.1*(1-u)=L.1-L.1*u := by ring
    rwa [he] at hu

/-- Independence of the set A_phi(w,L) for every weight and every pair of positive lengths. -/
def ActualTwoPointScaleInvariant (em : ∀ P : Prop, P ∨ ¬ P) (φ : C → C) : Prop :=
  ∀ (a : PositiveCut) (hb : HasPositiveLowerBound (1-a.1)) (L K : PositiveCut),
    normalizedTwoPointMeanSet em L a hb φ = normalizedTwoPointMeanSet em K a hb φ

theorem actualTwoPointScaleInvariant_iff_scalar (em : ∀ P : Prop, P ∨ ¬ P)
    {φ : C → C} (hφ : ∀ t, 0 ≤ t → 0 ≤ φ t) :
    ActualTwoPointScaleInvariant em φ ↔ IsCutIntervalScaleInvariant φ := by
  constructor
  · intro H w c x y hw hw' hc hx hy hxy
    let L : PositiveCut := ⟨x+y,hxy⟩
    let K : PositiveCut := positiveCutMul ⟨c,hc⟩ L
    let a : PositiveCut := ⟨w,hw⟩
    let u := cutRatio x L.1 L.2
    have hu : u*L.1=x := cutRatio_mul_cancel _ _ L.2
    have hu0 : 0 ≤ u := by
      apply le_of_cut_mul_le_mul_right L.2
      rwa [zero_mul,hu]
    have hu1 : u ≤ 1 := by
      apply le_of_cut_mul_le_mul_right L.2
      rw [one_mul,hu]
      exact le_add_of_nonneg_right hy
    have hLx : L.1*u=x := (mul_comm _ _).trans hu
    have hLy : L.1*(1-u)=y := by
      rw [mul_sub,mul_one,hLx]
      change x+y-x=y
      ring
    have hKx : K.1*u=c*x := by
      change c*(x+y)*u=c*x
      rw [mul_assoc,show (x+y)*u=x from hLx]
    have hKy : K.1*(1-u)=c*y := by
      change c*(x+y)*(1-u)=c*y
      rw [mul_assoc,show (x+y)*(1-u)=y from hLy]
    have h₁ := normalizedTwoPointMeanSet_mem_iff em L a hw' φ hφ u
    have h₂ := normalizedTwoPointMeanSet_mem_iff em K a hw' φ hφ u
    rw [hLx,hLy] at h₁
    rw [hKx,hKy] at h₂
    constructor
    · intro h
      have hm := h₁.mpr ⟨hu0,hu1,h⟩
      rw [H a hw' L K] at hm
      exact (h₂.mp hm).2.2
    · intro h
      have hm := h₂.mpr ⟨hu0,hu1,h⟩
      rw [← H a hw' L K] at hm
      exact (h₁.mp hm).2.2
  · intro H a hb L K
    apply Set.ext
    intro u
    rw [normalizedTwoPointMeanSet_mem_iff em L a hb φ hφ u,
      normalizedTwoPointMeanSet_mem_iff em K a hb φ hφ u]
    have splitSum : u+(1-u)=1 := by ring
    constructor
    · rintro ⟨h0,h1,h⟩
      have hc : 0 ≤ 1-u := sub_nonneg.mpr h1
      have hp : HasPositiveLowerBound (u+(1-u)) := splitSum.symm ▸ scaleOnePositive
      exact ⟨h0,h1,(H a.1 K.1 u (1-u) a.2 hb K.2 h0 hc hp).mp
        ((H a.1 L.1 u (1-u) a.2 hb L.2 h0 hc hp).mpr h)⟩
    · rintro ⟨h0,h1,h⟩
      have hc : 0 ≤ 1-u := sub_nonneg.mpr h1
      have hp : HasPositiveLowerBound (u+(1-u)) := splitSum.symm ▸ scaleOnePositive
      exact ⟨h0,h1,(H a.1 L.1 u (1-u) a.2 hb L.2 h0 hc hp).mp
        ((H a.1 K.1 u (1-u) a.2 hb K.2 h0 hc hp).mpr h)⟩

/-- Literal native `prop:two-point-scale-invariance`, including the zero endpoint. -/
theorem twoPoint_scale_invariance (em : ∀ P : Prop, P ∨ ¬ P)
    {φ : C → C} (hφ : AdmissibleLoss φ) :
    ActualTwoPointScaleInvariant em φ ↔ ∃ (c p : C), HasPositiveLowerBound c ∧
      ∃ hp : 1 ≤ p, ∀ t : C, 0 ≤ t → φ t = c*cutNonnegativePower p hp t := by
  rw [actualTwoPointScaleInvariant_iff_scalar em hφ.nonnegative,
    admissibleLoss_scaleInvariant_iff_power em hφ]
  constructor
  · rintro ⟨p,hp,H⟩
    refine ⟨φ 1,p,hφ.positiveAtOne,hp,fun t ht => ?_⟩
    rcases em (HasPositiveLowerBound t) with h | h
    · have he := H ⟨t,h⟩
      simpa only [cutNonnegativePower_eq_of_positive p hp ⟨t,h⟩] using he
    · have he : t=0 := BracketedReal.le_antisymm (cut_le_zero_of_not_hasPositiveLowerBound h) ht
      rw [he,hφ.zero,cutNonnegativePower_eq_zero hp le_rfl,mul_zero]
  · rintro ⟨c,p,_,hp,H⟩
    have h1 := H 1 scaleOnePositive.nonneg
    rw [cutNonnegativePower_eq_of_positive p hp ⟨1,scaleOnePositive⟩] at h1
    have he : (cutPower (⟨1,scaleOnePositive⟩ : PositiveCut) p).1 = 1 := by
      have hE : cutExponentialTaylor.equiv 0 = (⟨1,scaleOnePositive⟩ : PositiveCut) :=
        Subtype.ext cutExponentialTaylor.exp_zero
      change (cutExponentialTaylor.equiv
        (p*cutExponentialTaylor.equiv.symm (⟨1,scaleOnePositive⟩ : PositiveCut))).1 = 1
      rw [← hE,cutExponentialTaylor.equiv.symm_apply_apply,mul_zero]
      exact cutExponentialTaylor.exp_zero
    rw [he,mul_one] at h1
    refine ⟨p,hp,fun x => ?_⟩
    have h := H x.1 x.2.nonneg
    rwa [cutNonnegativePower_eq_of_positive p hp x,← h1] at h

end PhiMeans.ChoiceFree.PHI1
