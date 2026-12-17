module

public import PHI1Paper.TwoPointInterval
public import PHI1Paper.TwoPointPowerMinimizer

@[expose] public section

namespace PhiMeans.ChoiceFree.PHI1
open Set BracketedReal ExtendedCutIntegral
set_option autoImplicit false
local notation "C" => CutReal
local notation "Q" => ConstructiveRational
local notation "q" => (ofBase : Q → C)
private local instance : IsOrderedRing C := FiniteMeasurablePartition.cutOrderedRing

/-- The actual power mean set agrees with the earlier scalar minimizer
relation on the entire interval, for every real exponent at least one. -/
theorem twoPointInterval_power_mem_iff (em : ∀ P : Prop, P ∨ ¬ P) (L a : PositiveCut)
    (hb : HasPositiveLowerBound (1-a.1)) (p : C) (hp : 1 ≤ p) (x : TwoPointInterval L.1) :
    x ∈ radialMinimizers (twoPointIntervalMeasure em L a hb) (twoPointIntervalMetric L.1)
      (cutNonnegativePower p hp) ↔ IsCutTwoPointPowerMinimizer L.1 a.1 (1-a.1) p hp x.1 := by
  have hφ (t : C) (_ : 0 ≤ t) := cutNonnegativePower_nonneg p hp t
  constructor
  · intro h
    refine ⟨x.2.1,x.2.2,fun u hu huL => ?_⟩
    have H := h (⟨u,hu,huL⟩ : TwoPointInterval L.1)
    erw [twoPointInterval_objective em L a hb _ hφ x,
      twoPointInterval_objective em L a hb _ hφ (⟨u,hu,huL⟩ : TwoPointInterval L.1)] at H
    exact H
  · rintro ⟨_,_,h⟩ y
    rw [twoPointInterval_objective em L a hb _ hφ,twoPointInterval_objective em L a hb _ hφ]
    exact h y.1 y.2.1 y.2.2

/-- At every exponent greater than one there is exactly one power mean,
and its coordinate is the displayed closed-form split. -/
theorem twoPointInterval_power_explicit (em : ∀ P : Prop, P ∨ ¬ P) (L a : PositiveCut)
    (hb : HasPositiveLowerBound (1-a.1)) (p : C) (hp : 1 ≤ p)
    (hExp : HasPositiveLowerBound (p-1)) (x : TwoPointInterval L.1) :
    x ∈ radialMinimizers (twoPointIntervalMeasure em L a hb) (twoPointIntervalMetric L.1)
      (cutNonnegativePower p hp) ↔ x.1 =
        (cutTwoPointPowerPart L a ⟨1-a.1,hb⟩ ⟨p-1,hExp⟩).1 :=
  (twoPointInterval_power_mem_iff em L a hb p hp x).trans
    (cutTwoPointPowerMinimizer_iff_explicit L a hb p hp hExp x.1)

theorem twoPointInterval_power_existsUnique (em : ∀ P : Prop, P ∨ ¬ P) (L a : PositiveCut)
    (hb : HasPositiveLowerBound (1-a.1)) (p : C) (hp : 1 ≤ p)
    (hExp : HasPositiveLowerBound (p-1)) :
    ∃! x : TwoPointInterval L.1, x ∈ radialMinimizers (twoPointIntervalMeasure em L a hb)
      (twoPointIntervalMetric L.1) (cutNonnegativePower p hp) := by
  let b : PositiveCut := ⟨1-a.1,hb⟩
  let σ : PositiveCut := ⟨p-1,hExp⟩
  let t := cutTwoPointPowerPart L a b σ
  have htL : t.1 ≤ L.1 := (le_add_of_nonneg_right (cutTwoPointPowerPart L b a σ).2.nonneg).trans_eq
    (cutTwoPointPowerPart_add_swap L a b σ)
  let x : TwoPointInterval L.1 := ⟨t.1,t.2.nonneg,htL⟩
  exact ⟨x,(twoPointInterval_power_explicit em L a hb p hp hExp x).mpr rfl,
    fun y hy => Subtype.ext ((twoPointInterval_power_explicit em L a hb p hp hExp y).mp hy)⟩

/-- The odds-ratio form for every actual interval minimizer with p > 1. -/
theorem twoPointInterval_power_odds (em : ∀ P : Prop, P ∨ ¬ P) (L a : PositiveCut)
    (hb : HasPositiveLowerBound (1-a.1)) (p : C) (hp : 1 ≤ p)
    (hExp : HasPositiveLowerBound (p-1)) (x : TwoPointInterval L.1)
    (hx : x ∈ radialMinimizers (twoPointIntervalMeasure em L a hb)
      (twoPointIntervalMetric L.1) (cutNonnegativePower p hp)) :
    ∃ hDen : HasPositiveLowerBound (L.1-x.1),
      cutRatio x.1 (L.1-x.1) hDen =
        (cutTwoPointPowerOdds a ⟨1-a.1,hb⟩ ⟨p-1,hExp⟩).1 := by
  let b : PositiveCut := ⟨1-a.1,hb⟩
  let σ : PositiveCut := ⟨p-1,hExp⟩
  rw [(twoPointInterval_power_explicit em L a hb p hp hExp x).mp hx]
  have hComp : L.1-(cutTwoPointPowerPart L a b σ).1 = (cutTwoPointPowerPart L b a σ).1 := by
    rw [← cutTwoPointPowerPart_add_swap L a b σ,add_sub_cancel_left]
  rw [hComp]
  exact ⟨(cutTwoPointPowerPart L b a σ).2,cutTwoPointPowerPart_ratio L a b σ⟩

theorem twoPointInterval_power_one_left (em : ∀ P : Prop, P ∨ ¬ P) (L a : PositiveCut)
    (hb : HasPositiveLowerBound (1-a.1)) (h : HasPositiveLowerBound (a.1-(1-a.1)))
    (x : TwoPointInterval L.1) :
    x ∈ radialMinimizers (twoPointIntervalMeasure em L a hb) (twoPointIntervalMetric L.1)
      (cutNonnegativePower 1 le_rfl) ↔ x = twoPointLeft L := by
  rw [twoPointInterval_power_mem_iff,cutTwoPointPowerMinimizer_one_of_leftWeight L.2.nonneg h]
  exact ⟨fun H => Subtype.ext H,fun H => congrArg Subtype.val H⟩

theorem twoPointInterval_power_one_right (em : ∀ P : Prop, P ∨ ¬ P) (L a : PositiveCut)
    (hb : HasPositiveLowerBound (1-a.1)) (h : HasPositiveLowerBound ((1-a.1)-a.1))
    (x : TwoPointInterval L.1) :
    x ∈ radialMinimizers (twoPointIntervalMeasure em L a hb) (twoPointIntervalMetric L.1)
      (cutNonnegativePower 1 le_rfl) ↔ x = twoPointRight L := by
  rw [twoPointInterval_power_mem_iff,cutTwoPointPowerMinimizer_one_of_rightWeight L.2.nonneg h]
  exact ⟨fun H => Subtype.ext H,fun H => congrArg Subtype.val H⟩

theorem twoPointInterval_power_one_equal (em : ∀ P : Prop, P ∨ ¬ P) (L a : PositiveCut)
    (hb : HasPositiveLowerBound (1-a.1)) (h : a.1 = 1-a.1) :
    radialMinimizers (twoPointIntervalMeasure em L a hb) (twoPointIntervalMetric L.1)
      (cutNonnegativePower 1 le_rfl) = univ := by
  apply Set.ext
  intro x
  rw [twoPointInterval_power_mem_iff,cutTwoPointPowerMinimizer_one_of_equalWeight h]
  exact ⟨fun _ => trivial,fun _ => x.2⟩

/-- The three limits hold for every point in the actual power mean set. -/
theorem twoPointInterval_power_at_infinity (em : ∀ P : Prop, P ∨ ¬ P) (L a : PositiveCut)
    (hb : HasPositiveLowerBound (1-a.1)) {ε : Q} (hε : 0 < ε) :
    ∃ M > (0 : Q), ∀ (p : C) (hp : 1 ≤ p) (hExp : HasPositiveLowerBound (p-1)),
      q M ≤ p-1 → ∀ x ∈ radialMinimizers (twoPointIntervalMeasure em L a hb)
        (twoPointIntervalMetric L.1) (cutNonnegativePower p hp),
      cutDistanceData.dist x.1 (L.1*q (natReciprocal 1)) ≤ q ε := by
  obtain ⟨M,hM,H⟩ := cutTwoPointPowerPart_at_infinity L a ⟨1-a.1,hb⟩ hε
  refine ⟨M,hM,fun p hp hExp hM' x hx => ?_⟩
  rw [(twoPointInterval_power_explicit em L a hb p hp hExp x).mp hx]
  exact H ⟨p-1,hExp⟩ hM'

theorem twoPointInterval_power_at_one_left (em : ∀ P : Prop, P ∨ ¬ P) (L a : PositiveCut)
    (hb : HasPositiveLowerBound (1-a.1)) (h : HasPositiveLowerBound (a.1-(1-a.1)))
    {ε : Q} (hε : 0 < ε) :
    ∃ δ > (0 : Q), ∀ (p : C) (hp : 1 ≤ p) (hExp : HasPositiveLowerBound (p-1)),
      p-1 ≤ q δ → ∀ x ∈ radialMinimizers (twoPointIntervalMeasure em L a hb)
        (twoPointIntervalMetric L.1) (cutNonnegativePower p hp), x.1 ≤ q ε := by
  obtain ⟨δ,hδ,H⟩ := cutTwoPointPowerPart_at_one_of_leftWeight L a ⟨1-a.1,hb⟩ h hε
  refine ⟨δ,hδ,fun p hp hExp hδ' x hx => ?_⟩
  rw [(twoPointInterval_power_explicit em L a hb p hp hExp x).mp hx]
  exact H ⟨p-1,hExp⟩ hδ'

theorem twoPointInterval_power_at_one_right (em : ∀ P : Prop, P ∨ ¬ P) (L a : PositiveCut)
    (hb : HasPositiveLowerBound (1-a.1)) (h : HasPositiveLowerBound ((1-a.1)-a.1))
    {ε : Q} (hε : 0 < ε) :
    ∃ δ > (0 : Q), ∀ (p : C) (hp : 1 ≤ p) (hExp : HasPositiveLowerBound (p-1)),
      p-1 ≤ q δ → ∀ x ∈ radialMinimizers (twoPointIntervalMeasure em L a hb)
        (twoPointIntervalMetric L.1) (cutNonnegativePower p hp), L.1-x.1 ≤ q ε := by
  obtain ⟨δ,hδ,H⟩ := cutTwoPointPowerPart_at_one_of_rightWeight L a ⟨1-a.1,hb⟩ h hε
  refine ⟨δ,hδ,fun p hp hExp hδ' x hx => ?_⟩
  rw [(twoPointInterval_power_explicit em L a hb p hp hExp x).mp hx]
  exact H ⟨p-1,hExp⟩ hδ'

end PhiMeans.ChoiceFree.PHI1
