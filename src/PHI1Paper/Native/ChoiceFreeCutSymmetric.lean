module

public import PHI1Paper.Native.ChoiceFreeTruncatedIntegral
public import PHI1Paper.Native.ChoiceFreeCutScaleBalance
@[expose] public section

/-! # The cut-valued metric-measure symmetry inequality

The loss difference is paired with its pullback by a measure-preserving
exchange. The product form of the pair gives the weak comparison without
deciding the order of the two radii. A simple indicator turns a uniform
strict gap on a positive-mass event into a witnessed strict integral gap.
-/

namespace PhiMeans.ChoiceFree

open Set BracketedReal

local notation "C" => CutReal
local notation "Q" => ConstructiveRational

private local instance (priority := 2000) : AddLeftReflectLE C where
  le_of_add_le_add_left {a _ _} hab := by
    have hl := BracketedReal.add_le_add (le_rfl : -a ≤ -a) hab
    simpa only [← _root_.add_assoc, neg_add_cancel, _root_.zero_add] using hl

private theorem cut_mul_nonneg {a b : C} (ha : 0 ≤ a) (hb : 0 ≤ b) : 0 ≤ a * b := by
  rw [signedMul_eq_mulNonneg ha hb]
  exact mulNonneg_nonneg a b ha hb

/-- The factor left after pairing the two weighted loss differences. -/
def cutPairedLossGap (density loss : C → C) (r s : C) : C :=
  (density r - density s) * (loss s - loss r)

/-- Opposing monotonicities make the paired gap nonnegative without deciding
which of the two cuts is greater. -/
theorem cutPairedLossGap_nonneg {density loss : C → C}
    (hDensity : Antitone density) (hLoss : Monotone loss) (r s : C) :
    0 ≤ cutPairedLossGap density loss r s := by
  have hrs (h : r ≤ s) : 0 ≤ cutPairedLossGap density loss r s :=
    cut_mul_nonneg (sub_nonneg.mpr (hDensity h)) (sub_nonneg.mpr (hLoss h))
  have hsr (h : s ≤ r) : 0 ≤ cutPairedLossGap density loss r s := by
    have hp := cut_mul_nonneg (sub_nonneg.mpr (hDensity h)) (sub_nonneg.mpr (hLoss h))
    have he : cutPairedLossGap density loss r s = (density s - density r) * (loss r - loss s) := by
      unfold cutPairedLossGap
      ring
    rwa [he]
  apply BracketedReal.le_of_not_not_le
  intro hn
  have hnot : ¬ r ≤ s := fun h => hn (hrs h)
  exact hn (hsr (FiniteMeasurablePartition.cut_le_of_not_ge hnot))

variable {X : Type*} [MeasurableSpace X]

namespace SimpleL1Representation

variable {μ : CutMeasure X} {f : X → C}

/-- A nonnegative represented function dominates a constant times the mass
of any decidable measurable event on which the constant is a lower bound. -/
theorem integral_ge_event (A : SimpleL1Representation μ f) (hn : ∀ x, 0 ≤ f x)
    (E : Set X) (hE : MeasurableSet E) (dE : ∀ x, Decidable (x ∈ E))
    (c : C) (hEF : ∀ x ∈ E, c ≤ f x) : c * μ.value E hE ≤ A.integral := by
  let S := CutSimpleFunction.indicator E hE dE c
  let U := UniformSimpleApproximation.ofSimple S
  let B := U.toSimpleL1Representation μ
  have hB : B.integral ≤ A.integral := by
    apply integral_mono
    intro x
    change S.toFun x ≤ f x
    cases dE x with
    | isTrue hx => rw [CutSimpleFunction.indicator_apply_mem _ _ _ _ hx]; exact hEF x hx
    | isFalse hx => rw [CutSimpleFunction.indicator_apply_not_mem _ _ _ _ hx]; exact hn x
  rwa [UniformSimpleApproximation.integral_toSimpleL1Representation,
    UniformSimpleApproximation.integral_ofSimple, CutSimpleFunction.integral_indicator] at hB

/-- A uniform positive lower bound on an event with positive witnessed mass
makes the integral positive with an explicit rational lower witness. -/
theorem integral_hasPositiveLowerBound_of_event (A : SimpleL1Representation μ f)
    (hn : ∀ x, 0 ≤ f x) (E : Set X) (hE : MeasurableSet E)
    (dE : ∀ x, Decidable (x ∈ E)) (hmass : HasPositiveLowerBound (μ.value E hE))
    (c : C) (hc : HasPositiveLowerBound c) (hEF : ∀ x ∈ E, c ≤ f x) :
    HasPositiveLowerBound A.integral :=
  (hasPositiveLowerBound_mul hc hmass).mono (A.integral_ge_event hn E hE dE c hEF)

end SimpleL1Representation

/-- An orbit exchange for the two radii, preserving the reference measure. -/
structure CutRadiusExchange (μ : CutMeasure X) (r s : X → C) where
  exchange : X → X
  measurable : Measurable exchange
  preserves : μ.map exchange measurable = μ
  involutive : Function.Involutive exchange
  exchange_center : ∀ x, r (exchange x) = s x

namespace CutRadiusExchange

variable {μ : CutMeasure X} {r s : X → C}

theorem exchange_competitor (A : CutRadiusExchange μ r s) (x : X) : s (A.exchange x) = r x := by
  have h := A.exchange_center (A.exchange x)
  rw [A.involutive x] at h
  exact h.symm

/-- A measurable measure-preserving isometric involution exchanging the two
centres induces an exchange of the associated radii. -/
def ofDistance (μ : CutMeasure X) (d : DistanceData C X) (p q : X)
    (T : X → X) (hT : Measurable T) (hμ : μ.map T hT = μ)
    (hi : Function.Involutive T) (hp : T p = q) (hd : ∀ x y, d.dist (T x) (T y) = d.dist x y) :
    CutRadiusExchange μ (fun x => d.dist x p) (fun x => d.dist x q) where
  exchange := T
  measurable := hT
  preserves := hμ
  involutive := hi
  exchange_center x := by
    have hq : T q = p := by rw [← hp, hi]
    rw [← hq, hd]

end CutRadiusExchange

/-- Density-weighted loss for the density about the first radius. -/
def cutWeightedLoss (density loss : C → C) (r s : X → C) (x : X) : C :=
  density (r x) * loss (s x)

/-- The paired pointwise gap is integrable. Its integral is twice the
competitor-minus-centre integral gap. -/
theorem exists_cutPairedLossGap_integral {μ : CutMeasure X} {r s : X → C}
    (A : CutRadiusExchange μ r s) (density loss : C → C)
    (H₀ : SimpleL1Representation μ (cutWeightedLoss density loss r r))
    (H₁ : SimpleL1Representation μ (cutWeightedLoss density loss r s)) :
    ∃ B : SimpleL1Representation μ (fun x => cutPairedLossGap density loss (r x) (s x)),
      B.integral = (H₁.integral - H₀.integral) + (H₁.integral - H₀.integral) := by
  let D := H₁.add (SimpleL1Representation.smul (-1) H₀)
  obtain ⟨D', hD'⟩ := SimpleL1Representation.integral_measurePreserving A.measurable A.preserves D
  let S := D.add D'
  have hS : S.integral = (H₁.integral - H₀.integral) + (H₁.integral - H₀.integral) := by
    rw [SimpleL1Representation.integral_add, hD']
    dsimp only [D]
    rw [SimpleL1Representation.integral_add, SimpleL1Representation.integral_smul]
    ring
  have he : (fun x =>
      (cutWeightedLoss density loss r s x + (-1) * cutWeightedLoss density loss r r x) +
      (cutWeightedLoss density loss r s (A.exchange x) +
        (-1) * cutWeightedLoss density loss r r (A.exchange x))) =
      fun x => cutPairedLossGap density loss (r x) (s x) := by
    funext x
    simp only [cutWeightedLoss, A.exchange_center, A.exchange_competitor, cutPairedLossGap]
    ring
  let B : SimpleL1Representation μ (fun x => cutPairedLossGap density loss (r x) (s x)) := he ▸ S
  refine ⟨B, ?_⟩
  rw [← SimpleL1Representation.integral_congr_target S B (congrFun he)]
  exact hS

private def halfCut : C := ofBase (fieldRatio (1 : Q) (1 + 1))

private theorem halfCut_nonnegative : 0 ≤ halfCut := ofBase_le_iff.mpr (by decide)

private theorem halfCut_add_self : halfCut + halfCut = 1 := by
  change ofBase (fieldRatio (1 : Q) (1 + 1)) + ofBase (fieldRatio (1 : Q) (1 + 1)) = ofBase (1 : Q)
  rw [← ofBase_add]
  exact congrArg ofBase (by decide)

/-- The centre's loss integral is minimal against a competitor related by a
measure-preserving radius exchange. -/
theorem cutSymmetric_integral_comparison {μ : CutMeasure X} {r s : X → C}
    (A : CutRadiusExchange μ r s) {density loss : C → C}
    (hDensity : Antitone density) (hLoss : Monotone loss)
    (H₀ : SimpleL1Representation μ (cutWeightedLoss density loss r r))
    (H₁ : SimpleL1Representation μ (cutWeightedLoss density loss r s)) : H₀.integral ≤ H₁.integral := by
  obtain ⟨B, hB⟩ := exists_cutPairedLossGap_integral A density loss H₀ H₁
  have hp := B.integral_nonneg (fun x => cutPairedLossGap_nonneg hDensity hLoss (r x) (s x))
  rw [hB] at hp
  have h := cut_mul_le_mul_left hp halfCut_nonnegative
  rw [mul_zero, mul_add, ← add_mul, halfCut_add_self, one_mul] at h
  exact sub_nonneg.mp h

/-- A positive-mass event with a uniform lower bound on the paired gap yields
a witnessed strictly positive competitor-minus-centre integral difference. -/
theorem cutSymmetric_integral_strict_gap {μ : CutMeasure X} {r s : X → C}
    (A : CutRadiusExchange μ r s) {density loss : C → C}
    (hDensity : Antitone density) (hLoss : Monotone loss)
    (H₀ : SimpleL1Representation μ (cutWeightedLoss density loss r r))
    (H₁ : SimpleL1Representation μ (cutWeightedLoss density loss r s))
    (E : Set X) (hE : MeasurableSet E) (dE : ∀ x, Decidable (x ∈ E))
    (hmass : HasPositiveLowerBound (μ.value E hE)) (c : C) (hc : HasPositiveLowerBound c)
    (hgap : ∀ x ∈ E, c ≤ cutPairedLossGap density loss (r x) (s x)) :
    HasPositiveLowerBound (H₁.integral - H₀.integral) := by
  obtain ⟨B, hB⟩ := exists_cutPairedLossGap_integral A density loss H₀ H₁
  have hp := B.integral_hasPositiveLowerBound_of_event
    (fun x => cutPairedLossGap_nonneg hDensity hLoss (r x) (s x)) E hE dE hmass c hc hgap
  rw [hB] at hp
  exact hp.add_cases.elim id id

omit [MeasurableSpace X] in
/-- Positive centre separation gives a ball on which the paired gap
has one witnessed positive lower bound. Only the density and loss
values at two nonnegative rational radii are compared strictly. -/
theorem exists_cutPairedLossGap_lower_on_center_ball (d : DistanceData C X) (p q : X)
    (hSep : HasPositiveLowerBound (d.dist p q)) {density loss : C → C}
    (hDensity : Antitone density) (hLoss : Monotone loss)
    (hDensityGap : ∀ {a b : Q}, 0 ≤ a → a < b → ofBase b ≤ d.dist p q →
      HasPositiveLowerBound (density (ofBase a) - density (ofBase b)))
    (hLossGap : ∀ {a b : Q}, 0 ≤ a → a < b → ofBase b ≤ d.dist p q →
      HasPositiveLowerBound (loss (ofBase b) - loss (ofBase a))) :
    ∃ r : Q, 0 < r ∧ ∃ c : C, HasPositiveLowerBound c ∧
      ∀ x, d.dist x p ≤ ofBase r → c ≤ cutPairedLossGap density loss (d.dist x p) (d.dist x q) := by
  obtain ⟨η,hη,hSep⟩ := hSep
  obtain ⟨r,hr,hSmall⟩ := UniformSimpleApproximation.exists_scalar_mul_tolerance (3 : C) hη
  have hr₀ : (0 : C) ≤ ofBase r := ofBase_le_iff.mpr hr.le
  have hRoom : (ofBase (r+r) : C) + ofBase r ≤ d.dist p q := calc
    _ = (3 : C)*ofBase r := by rw [ofBase_add]; ring
    _ ≤ cutAbs (3 : C)*ofBase r := cut_mul_le_mul_right (le_cutAbs _) hr₀
    _ ≤ ofBase η := hSmall
    _ ≤ d.dist p q := ofBase_le_of_lower hSep
  have hRad : r < r+r := lt_add_of_pos_right r hr
  have hb : (ofBase (r+r) : C) ≤ d.dist p q := (le_add_of_nonneg_right hr₀).trans hRoom
  let a := density (ofBase r) - density (ofBase (r+r))
  let b := loss (ofBase (r+r)) - loss (ofBase r)
  have ha : HasPositiveLowerBound a := hDensityGap hr.le hRad hb
  have hb' : HasPositiveLowerBound b := hLossGap hr.le hRad hb
  refine ⟨r,hr,a*b,hasPositiveLowerBound_mul ha hb',fun x hNear => ?_⟩
  have hFar : (ofBase (r+r) : C) ≤ d.dist x q := by
    have hPx : d.dist p x ≤ (ofBase r : C) := (d.symmetric p x).trans_le hNear
    have h := hRoom.trans ((d.triangle p x q).trans
      (BracketedReal.add_le_add hPx (BracketedReal.le_refl (d.dist x q))))
    have hs := sub_le_sub_right h (ofBase r)
    simpa only [add_sub_cancel_right,add_sub_cancel_left] using hs
  have hD : a ≤ density (d.dist x p) - density (d.dist x q) :=
    sub_le_sub (hDensity hNear) (hDensity hFar)
  have hL : b ≤ loss (d.dist x q) - loss (d.dist x p) :=
    sub_le_sub (hLoss hFar) (hLoss hNear)
  exact (cut_mul_le_mul_right hD hb'.nonneg).trans (cut_mul_le_mul_left hL (ha.nonneg.trans hD))

/-- Local positive mass can be supplied by a represented test function
that is nonpositive outside a small ball. -/
theorem cutSymmetric_integral_strict_gap_of_local_test (d : DistanceData C X) (p q : X)
    (hSep : HasPositiveLowerBound (d.dist p q)) {μ : CutMeasure X} {density loss : C → C}
    (A : CutRadiusExchange μ (fun x => d.dist x p) (fun x => d.dist x q))
    (hDensity : Antitone density) (hLoss : Monotone loss)
    (hDensityGap : ∀ {a b : Q}, 0 ≤ a → a < b → ofBase b ≤ d.dist p q →
      HasPositiveLowerBound (density (ofBase a) - density (ofBase b)))
    (hLossGap : ∀ {a b : Q}, 0 ≤ a → a < b → ofBase b ≤ d.dist p q →
      HasPositiveLowerBound (loss (ofBase b) - loss (ofBase a)))
    (H₀ : SimpleL1Representation μ
      (cutWeightedLoss density loss (fun x => d.dist x p) (fun x => d.dist x p)))
    (H₁ : SimpleL1Representation μ
      (cutWeightedLoss density loss (fun x => d.dist x p) (fun x => d.dist x q)))
    (hLocal : ∀ r : Q, 0 < r → ∃ ψ : X → C, ∃ T : SimpleL1Representation μ ψ,
      (∀ x, ψ x ≤ 1) ∧ (∀ x, ¬ d.dist x p ≤ ofBase r → ψ x ≤ 0) ∧ HasPositiveLowerBound T.integral) :
    HasPositiveLowerBound (H₁.integral - H₀.integral) := by
  obtain ⟨r,hr,c,hc,hGap⟩ :=
    exists_cutPairedLossGap_lower_on_center_ball d p q hSep hDensity hLoss hDensityGap hLossGap
  obtain ⟨ψ,T,hOne,hOutside,hT⟩ := hLocal r hr
  obtain ⟨B,hB⟩ := exists_cutPairedLossGap_integral A density loss H₀ H₁
  have hIntegral : c*T.integral ≤ B.integral := by
    rw [← SimpleL1Representation.integral_smul]
    apply (T.smul c).integral_mono B
    intro x
    apply BracketedReal.le_of_not_not_le
    intro hNot
    have hOutside' : ¬ d.dist x p ≤ ofBase r := fun hx =>
      hNot (((cut_mul_le_mul_left (hOne x) hc.nonneg).trans_eq (mul_one c)).trans (hGap x hx))
    exact hNot (((cut_mul_le_mul_left (hOutside x hOutside') hc.nonneg).trans_eq (mul_zero c)).trans
      (cutPairedLossGap_nonneg hDensity hLoss _ _))
  have hPositive := (hasPositiveLowerBound_mul hc hT).mono hIntegral
  rw [hB] at hPositive
  exact hPositive.add_cases.elim id id

end PhiMeans.ChoiceFree
