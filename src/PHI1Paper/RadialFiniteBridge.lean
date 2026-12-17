module

public import PHI1Paper.FiniteIntegralCore
public import PHI1Paper.LossGrowth
public import PHI1ACFree.CompactArgminCompactness

@[expose] public section

namespace PhiMeans.ChoiceFree.ExtendedCutIntegral
open Set BracketedReal
set_option autoImplicit false
local notation "C" => CutReal
local notation "Q" => ConstructiveRational
local notation "q" => (ofBase : Q → C)
private local instance : IsOrderedRing C := FiniteMeasurablePartition.cutOrderedRing
private local instance (priority := 2000) : IsOrderedRing Q :=
  BracketedReal.orderedRingOfStrictLinearOrder
private local instance (priority := 2000) : NoMaxOrder Q :=
  ⟨fun a => ⟨a + 1, lt_add_of_pos_right a ConstructiveRational.zero_lt_fraction_one⟩⟩
private local instance (priority := 2000) : AddLeftReflectLE C where
  le_of_add_le_add_left {a _ _} h := by
    have H := BracketedReal.add_le_add (le_rfl : -a ≤ -a) h
    simpa only [← _root_.add_assoc, neg_add_cancel, _root_.zero_add] using H
private local instance (priority := 2000) : AddRightReflectLE C where
  le_of_add_le_add_right {a _ _} h := by
    have H := BracketedReal.add_le_add h (le_rfl : -a ≤ -a)
    simpa only [_root_.add_assoc, add_neg_cancel, _root_.add_zero] using H

variable {X : Type*} [MeasurableSpace X]

private theorem radial_nat_nonnegative (n : ℕ) : (0 : Q) ≤ n := by
  induction n with
  | zero => rw [Nat.cast_zero]
  | succ n ih =>
    rw [Nat.cast_succ]
    exact _root_.add_nonneg ih ConstructiveRational.zero_lt_fraction_one.le

/-- One-point finiteness propagates to any other centre at a bounded distance.
This is the forward implication of PHI1's finiteness lemma at the actual
extended-objective interface, with an explicit finite growth coefficient. -/
theorem radial_finiteValue_of_growth (μ : CutMeasure X) (d : DistanceData C X)
    (φ : C → C) (hNonneg : ∀ t, 0 ≤ t → 0 ≤ φ t)
    (hMono : ∀ s t, 0 ≤ s → s ≤ t → φ s ≤ φ t)
    {G : C} (hG : 1 ≤ G)
    (hStep : ∀ t, 0 ≤ t → φ (t+1) ≤ G*(φ t+φ 1))
    (p z : X) (n : ℕ) (hDist : d.dist p z ≤ q (n : Q))
    (hFin : HasFiniteValue μ (fun y => φ (d.dist p y))) :
    HasFiniteValue μ (fun y => φ (d.dist z y)) := by
  have hOne : HasPositiveLowerBound (1 : C) :=
    ofBase_hasPositiveLowerBound ConstructiveRational.zero_lt_fraction_one
  have hPow : ∀ k : ℕ, (1 : C) ≤ G^k := by
    intro k
    induction k with
    | zero => rw [pow_zero]
    | succ k ih =>
        rw [pow_succ]
        exact ih.trans (le_mul_of_one_le_right (hOne.nonneg.trans ih) hG)
  have ha := hOne.mono (hPow n)
  have hb : 0 ≤ G^n*(q (n : Q)*φ 1) :=
    mul_nonneg ha.nonneg (mul_nonneg (ofBase_le_iff.mpr (radial_nat_nonnegative n)) (hNonneg 1 hOne.nonneg))
  apply hasFiniteValue_of_affine_domination μ (fun y => hNonneg _ (d.nonnegative p y)) ha hb hFin
  intro y
  have hd : d.dist z y ≤ d.dist p y+q (n : Q) := by
    calc
      _ ≤ d.dist z p+d.dist p y := d.triangle z p y
      _ = d.dist p y+d.dist p z := by rw [d.symmetric z p]; ring
      _ ≤ _ := BracketedReal.add_le_add le_rfl hDist
  calc
    _ ≤ φ (d.dist p y+q (n : Q)) := hMono _ _ (d.nonnegative z y) hd
    _ ≤ G^n*(φ (d.dist p y)+q (n : Q)*φ 1) := by
      simpa only [mul_one] using cutLoss_natStepGrowth hOne.nonneg hG (hNonneg 1 hOne.nonneg)
        hStep (d.nonnegative p y) n
    _ = _ := by ring

/-- The distance bound itself follows from the Archimedean property, so the
one-centre finiteness implication needs no supplied radius or representation. -/
theorem radial_finiteValue_everywhere_of_growth (μ : CutMeasure X) (d : DistanceData C X)
    (φ : C → C) (hNonneg : ∀ t, 0 ≤ t → 0 ≤ φ t)
    (hMono : ∀ s t, 0 ≤ s → s ≤ t → φ s ≤ φ t)
    {G : C} (hG : 1 ≤ G)
    (hStep : ∀ t, 0 ≤ t → φ (t+1) ≤ G*(φ t+φ 1))
    (p : X) (hFin : HasFiniteValue μ (fun y => φ (d.dist p y))) :
    ∀ z, HasFiniteValue μ (fun y => φ (d.dist z y)) := by
  intro z
  obtain ⟨r,_,hr⟩ := UniformSimpleApproximation.exists_pos_ofBase_ge (d.dist p z)
  obtain ⟨n,hn⟩ := Archimedean.arch r (by decide : (0 : Q) < 1)
  exact radial_finiteValue_of_growth μ d φ hNonneg hMono hG hStep p z n
    (hr.trans (ofBase_le_iff.mpr (by simpa only [nsmul_one] using hn))) hFin

/-- Actual finite objective values at all centres, without selecting a
representation family. -/
def finiteRadialObjective (em : ∀ P : Prop, P ∨ ¬ P) (μ : CutMeasure X)
    (d : DistanceData C X) (φ : C → C)
    (hn : ∀ t, 0 ≤ t → 0 ≤ φ t)
    (hFin : ∀ x, HasFiniteValue μ (fun y => φ (d.dist x y))) (x : X) : C :=
  finiteValue em μ (fun y => φ (d.dist x y)) (fun y => hn _ (d.nonnegative x y)) (hFin x)

/-- Ordering the extended cuts and ordering their finite values give the
same population argmin set. -/
theorem radialMinimizers_eq_finiteArgmin (em : ∀ P : Prop, P ∨ ¬ P) (μ : CutMeasure X)
    (d : DistanceData C X) (φ : C → C)
    (hn : ∀ t, 0 ≤ t → 0 ≤ φ t)
    (hFin : ∀ x, HasFiniteValue μ (fun y => φ (d.dist x y))) :
    radialMinimizers μ d φ = PHI1ACFree.CompactAnalysis.cutArgminSet (finiteRadialObjective em μ d φ hn hFin) univ := by
  apply Set.ext
  intro x
  constructor
  · intro hx
    refine ⟨trivial,fun y _ => ?_⟩
    have hxy := hx y
    change lowerIntegral μ (fun z => φ (d.dist x z)) ⊆
      lowerIntegral μ (fun z => φ (d.dist y z)) at hxy
    rw [finiteValue_lower em μ (fun z => hn _ (d.nonnegative x z)) (hFin x),
      finiteValue_lower em μ (fun z => hn _ (d.nonnegative y z)) (hFin y)] at hxy
    exact hxy
  · intro hx y
    change lowerIntegral μ (fun z => φ (d.dist x z)) ⊆
      lowerIntegral μ (fun z => φ (d.dist y z))
    rw [finiteValue_lower em μ (fun z => hn _ (d.nonnegative x z)) (hFin x),
      finiteValue_lower em μ (fun z => hn _ (d.nonnegative y z)) (hFin y)]
    exact hx.2 y trivial


end PhiMeans.ChoiceFree.ExtendedCutIntegral
