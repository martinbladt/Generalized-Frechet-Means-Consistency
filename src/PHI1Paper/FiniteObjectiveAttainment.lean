module

public import PHI1Paper.LossInverseScalar
public import PHI1Paper.RadialRegularity
public import PHI1Paper.RadialPairBound
public import PHI1Paper.CompactLocalization

@[expose] public section

namespace PhiMeans.ChoiceFree.ExtendedCutIntegral

open Set BracketedReal PHI1ACFree.CompactAnalysis

set_option autoImplicit false

universe u
variable {X : Type u} [MeasurableSpace X]

local notation "C" => CutReal
local notation "Q" => ConstructiveRational
local notation "q" => (ofBase : Q → C)

private local instance (priority := 2000) : IsOrderedRing Q :=
  BracketedReal.orderedRingOfStrictLinearOrder
private local instance (priority := 2000) : NoMaxOrder Q :=
  ⟨fun a => ⟨a + 1, lt_add_of_pos_right a ConstructiveRational.zero_lt_fraction_one⟩⟩
private local instance : IsOrderedRing C := FiniteMeasurablePartition.cutOrderedRing

/-- The midpoint estimate bounds the half-distance loss throughout the
anchor sublevel, before any minimizer has been shown to exist. -/
theorem finiteRadialObjective_sublevel_half_loss_le
    (em : ∀ P : Prop, P ∨ ¬ P) (μ : CutMeasure X) (hProb : μ.total = 1)
    (d : DistanceData C X)
    (hBorel : ∀ U : Set X, @IsOpen X (cutDistanceTopology d) U → MeasurableSet U)
    (φ : C → C) (hc : HasNonnegativeCutChordConvexity φ)
    (hn : ∀ t, 0 ≤ t → 0 ≤ φ t)
    (hm : ∀ s t, 0 ≤ s → s ≤ t → φ s ≤ φ t)
    (hFin : ∀ x, HasFiniteValue μ (fun y => φ (d.dist x y)))
    (anchor x : X)
    (hx : finiteRadialObjective em μ d φ hn hFin x ≤
      finiteRadialObjective em μ d φ hn hFin anchor) :
    φ (cutPopulationHalf (d.dist x anchor)) ≤
      finiteRadialObjective em μ d φ hn hFin anchor := by
  let F := finiteRadialObjective em μ d φ hn hFin
  have H := radial_finiteValue_pair_bound em μ hProb d hBorel φ hc hn hm
    x anchor (hFin x) (hFin anchor)
  change φ (cutPopulationHalf (d.dist x anchor)) +
    φ (cutPopulationHalf (d.dist x anchor)) ≤ F x + F anchor at H
  have hTwo : HasPositiveLowerBound (1+1 : C) := by
    have Hpos := ofBase_hasPositiveLowerBound (by decide : (0 : Q) < 1+1)
    rwa [ofBase_add] at Hpos
  apply le_of_cut_mul_le_mul_right hTwo
  have H' := H.trans (BracketedReal.add_le_add hx (le_rfl : F anchor ≤ F anchor))
  simpa only [mul_add, mul_one] using H'

/-- The inverse radius at the anchor controls its entire sublevel. -/
theorem finiteRadialObjective_sublevel_distance_le_inverse_value
    (em : ∀ P : Prop, P ∨ ¬ P) (μ : CutMeasure X) (hProb : μ.total = 1)
    (d : DistanceData C X)
    (hBorel : ∀ U : Set X, @IsOpen X (cutDistanceTopology d) U → MeasurableSet U)
    (φ : C → C) (hc : HasNonnegativeCutChordConvexity φ)
    (hn : ∀ t, 0 ≤ t → 0 ≤ φ t)
    (hm : ∀ s t, 0 ≤ s → s ≤ t → φ s ≤ φ t)
    (hStrict : ∀ a b, 0 ≤ a → HasPositiveLowerBound (b-a) →
      HasPositiveLowerBound (φ b-φ a))
    (hFin : ∀ x, HasFiniteValue μ (fun y => φ (d.dist x y)))
    (anchor x : X)
    (hx : finiteRadialObjective em μ d φ hn hFin x ≤
      finiteRadialObjective em μ d φ hn hFin anchor)
    {r : C} (hr : 0 ≤ r)
    (hInverse : φ r = finiteRadialObjective em μ d φ hn hFin anchor) :
    d.dist x anchor ≤ r+r := by
  have hLoss := finiteRadialObjective_sublevel_half_loss_le
    em μ hProb d hBorel φ hc hn hm hFin anchor x hx
  have hHalf : cutPopulationHalf (d.dist x anchor) ≤ r := by
    apply sub_nonpos.mp
    apply cut_le_zero_of_not_hasPositiveLowerBound
    intro hp
    have hp' := hStrict r (cutPopulationHalf (d.dist x anchor)) hr hp
    rw [hInverse] at hp'
    obtain ⟨e, he, hLower⟩ := hp'
    exact (not_le_of_gt he) (ofBase_le_iff.mp
      ((ofBase_le_of_lower hLower).trans (sub_nonpos.mpr hLoss)))
  exact (cutPopulationHalf_add_self (d.dist x anchor)).symm.trans_le
    (BracketedReal.add_le_add hHalf hHalf)

/-- A canonical integer ball contains the whole anchor sublevel. The
integer is existential; no choice of radii indexed by losses is made. -/
theorem finiteRadialObjective_exists_integer_sublevelTrap
    (em : ∀ P : Prop, P ∨ ¬ P) (μ : CutMeasure X) (hProb : μ.total = 1)
    (d : DistanceData C X)
    (hBorel : ∀ U : Set X, @IsOpen X (cutDistanceTopology d) U → MeasurableSet U)
    (φ : C → C) (hc : HasNonnegativeCutChordConvexity φ) (h0 : φ 0 = 0)
    (hn : ∀ t, 0 ≤ t → 0 ≤ φ t)
    (hm : ∀ s t, 0 ≤ s → s ≤ t → φ s ≤ φ t)
    (hStrict : ∀ a b, 0 ≤ a → HasPositiveLowerBound (b-a) →
      HasPositiveLowerBound (φ b-φ a))
    (h1 : HasPositiveLowerBound (φ 1))
    (hFin : ∀ x, HasFiniteValue μ (fun y => φ (d.dist x y))) (anchor : X) :
    ∃ n : ℕ, ∀ x, finiteRadialObjective em μ d φ hn hFin x ≤
      finiteRadialObjective em μ d φ hn hFin anchor →
      x ∈ cutIntegerClosedBall d anchor n := by
  let F := finiteRadialObjective em μ d φ hn hFin
  have hF0 : 0 ≤ F anchor := finiteRadialObjective_nonnegative em μ d φ hn hFin anchor
  let r := cutLossInverse em φ hc h0 hm h1 (F anchor) hF0
  have hInv := cutLossInverse_spec em φ hc h0 hn hm h1 (F anchor) hF0
  obtain ⟨B, _, hB⟩ := UniformSimpleApproximation.exists_pos_ofBase_ge (r+r)
  obtain ⟨n, hnB⟩ := Archimedean.arch B (by decide : (0 : Q) < 1)
  have hBn : B ≤ (n : Q) := by simpa only [nsmul_one] using hnB
  have hBsucc : B ≤ ((n+1 : ℕ) : Q) := by
    rw [Nat.cast_add, Nat.cast_one]
    exact hBn.trans (le_add_of_nonneg_right ConstructiveRational.zero_lt_fraction_one.le)
  refine ⟨n, fun x hx => ?_⟩
  change d.dist anchor x ≤ q ((n+1 : ℕ) : Q)
  rw [d.symmetric anchor x]
  exact (finiteRadialObjective_sublevel_distance_le_inverse_value
    em μ hProb d hBorel φ hc hn hm hStrict hFin anchor x hx hInv.1 hInv.2).trans
      (hB.trans (ofBase_le_iff.mpr hBsucc))

/-- With bounded-ball continuity, properness yields a nonempty compact
set of global minimizers of the actual extended objective. -/
theorem radialMinimizers_nonempty_compact_of_finite_and_ballModulus
    (em : ∀ P : Prop, P ∨ ¬ P) (μ : CutMeasure X) (hProb : μ.total = 1)
    (d : DistanceData C X)
    (hBorel : ∀ U : Set X, @IsOpen X (cutDistanceTopology d) U → MeasurableSet U)
    (φ : C → C) (hc : HasNonnegativeCutChordConvexity φ) (h0 : φ 0 = 0)
    (hn : ∀ t, 0 ≤ t → 0 ≤ φ t)
    (hm : ∀ s t, 0 ≤ s → s ≤ t → φ s ≤ φ t)
    (hStrict : ∀ a b, 0 ≤ a → HasPositiveLowerBound (b-a) →
      HasPositiveLowerBound (φ b-φ a))
    (h1 : HasPositiveLowerBound (φ 1))
    (hFin : ∀ x, HasFiniteValue μ (fun y => φ (d.dist x y))) (anchor : X)
    (hProper : ∀ n, HasFiniteCutOpenSubcovers.{u,u} d (cutIntegerClosedBall d anchor n))
    (hMod : ∀ n, CutUniformScalarModulus d (cutIntegerClosedBall d anchor n)
      (finiteRadialObjective em μ d φ hn hFin)) :
    (radialMinimizers μ d φ).Nonempty ∧
      HasFiniteCutOpenSubcovers.{u,u} d (radialMinimizers μ d φ) := by
  obtain ⟨n, hTrap⟩ := finiteRadialObjective_exists_integer_sublevelTrap
    em μ hProb d hBorel φ hc h0 hn hm hStrict h1 hFin anchor
  rw [radialMinimizers_eq_finiteArgmin em μ d φ hn hFin]
  exact cutArgminSet_univ_nonempty_compact_of_sublevelTrap_of_em
    d (hProper n) (hMod n) em anchor (hTrap anchor le_rfl) hTrap

/-- All analytic inputs to global attainment follow from the finite
growth bound and finiteness at a single point. The measure and native
proper metric are supplied, with no representation family or inverse
radius as an additional hypothesis. -/
theorem radialMinimizers_nonempty_compact_of_onePoint_finite
    (em : ∀ P : Prop, P ∨ ¬ P) (μ : CutMeasure X) (hProb : μ.total = 1)
    (d : DistanceData C X)
    (hBorel : ∀ U : Set X, @IsOpen X (cutDistanceTopology d) U → MeasurableSet U)
    (φ : C → C) (hc : HasNonnegativeCutChordConvexity φ) (h0 : φ 0 = 0)
    (hn : ∀ t, 0 ≤ t → 0 ≤ φ t)
    (hm : ∀ s t, 0 ≤ s → s ≤ t → φ s ≤ φ t)
    (hStrict : ∀ a b, 0 ≤ a → HasPositiveLowerBound (b-a) →
      HasPositiveLowerBound (φ b-φ a))
    (h1 : HasPositiveLowerBound (φ 1)) (hGrowth : HasFiniteCutStepGrowth φ 1)
    (anchor : X)
    (hAt : HasFiniteValue μ (fun y => φ (d.dist anchor y)))
    (hProper : ∀ n, HasFiniteCutOpenSubcovers.{u,u} d (cutIntegerClosedBall d anchor n)) :
    (radialMinimizers μ d φ).Nonempty ∧
      HasFiniteCutOpenSubcovers.{u,u} d (radialMinimizers μ d φ) := by
  obtain ⟨G, hG, hStep⟩ := hGrowth
  let hFin := radial_finiteValue_everywhere_of_growth μ d φ hn hm hG hStep anchor hAt
  apply radialMinimizers_nonempty_compact_of_finite_and_ballModulus
    em μ hProb d hBorel φ hc h0 hn hm hStrict h1 hFin anchor hProper
  intro n
  exact finiteRadialObjective_uniformScalarModulus_of_bounded
    em μ d φ hc hn hm hG hStep hFin anchor (n+1) (fun _ hx => hx)

/-- The inverse at one attained minimum is one common radius for all
pairs of minimizers. In particular it is not selected anew for each pair. -/
theorem radialMinimizers_exists_common_diameter_radius
    (em : ∀ P : Prop, P ∨ ¬ P) (μ : CutMeasure X) (hProb : μ.total = 1)
    (d : DistanceData C X)
    (hBorel : ∀ U : Set X, @IsOpen X (cutDistanceTopology d) U → MeasurableSet U)
    (φ : C → C) (hc : HasNonnegativeCutChordConvexity φ) (h0 : φ 0 = 0)
    (hn : ∀ t, 0 ≤ t → 0 ≤ φ t)
    (hm : ∀ s t, 0 ≤ s → s ≤ t → φ s ≤ φ t)
    (hStrict : ∀ a b, 0 ≤ a → HasPositiveLowerBound (b-a) →
      HasPositiveLowerBound (φ b-φ a))
    (h1 : HasPositiveLowerBound (φ 1))
    (hFin : ∀ x, HasFiniteValue μ (fun y => φ (d.dist x y)))
    (m : X) (hmMin : m ∈ radialMinimizers μ d φ) :
    ∃ r : C, 0 ≤ r ∧ φ r = finiteRadialObjective em μ d φ hn hFin m ∧
      ∀ y ∈ radialMinimizers μ d φ, ∀ z ∈ radialMinimizers μ d φ,
        d.dist y z ≤ r+r := by
  let F := finiteRadialObjective em μ d φ hn hFin
  have hF0 : 0 ≤ F m := finiteRadialObjective_nonnegative em μ d φ hn hFin m
  let r := cutLossInverse em φ hc h0 hm h1 (F m) hF0
  have hInv := cutLossInverse_spec em φ hc h0 hn hm h1 (F m) hF0
  have hMin : IsCutMinOn F univ m := by
    rw [radialMinimizers_eq_finiteArgmin em μ d φ hn hFin] at hmMin
    exact hmMin
  refine ⟨r, hInv.1, hInv.2, fun y hy z hz => ?_⟩
  have hyMin : IsCutMinOn F univ y := by
    rw [radialMinimizers_eq_finiteArgmin em μ d φ hn hFin] at hy
    exact hy
  have hzMin : IsCutMinOn F univ z := by
    rw [radialMinimizers_eq_finiteArgmin em μ d φ hn hFin] at hz
    exact hz
  apply finiteRadialObjective_sublevel_distance_le_inverse_value
    em μ hProb d hBorel φ hc hn hm hStrict hFin z y (hyMin.2 z trivial) hInv.1
  exact hInv.2.trans (IsCutMinOn.value_eq hMin hzMin)

/-- PHI1's population existence, compactness and diameter conclusion at
the actual lower-integral interface. The displayed value is attained and
is a lower bound for every objective value; it therefore is the infimum.
Only one-point finiteness and finite growth are assumed analytically. -/
theorem radialMinimizers_nonempty_compact_diameter_of_onePoint_finite
    (em : ∀ P : Prop, P ∨ ¬ P) (μ : CutMeasure X) (hProb : μ.total = 1)
    (d : DistanceData C X)
    (hBorel : ∀ U : Set X, @IsOpen X (cutDistanceTopology d) U → MeasurableSet U)
    (φ : C → C) (hc : HasNonnegativeCutChordConvexity φ) (h0 : φ 0 = 0)
    (hn : ∀ t, 0 ≤ t → 0 ≤ φ t)
    (hm : ∀ s t, 0 ≤ s → s ≤ t → φ s ≤ φ t)
    (hStrict : ∀ a b, 0 ≤ a → HasPositiveLowerBound (b-a) →
      HasPositiveLowerBound (φ b-φ a))
    (h1 : HasPositiveLowerBound (φ 1)) (hGrowth : HasFiniteCutStepGrowth φ 1)
    (anchor : X) (hAt : HasFiniteValue μ (fun y => φ (d.dist anchor y)))
    (hProper : ∀ n, HasFiniteCutOpenSubcovers.{u,u} d (cutIntegerClosedBall d anchor n)) :
    HasFiniteCutOpenSubcovers.{u,u} d (radialMinimizers μ d φ) ∧
      ∃ m ∈ radialMinimizers μ d φ, ∃ r : C, 0 ≤ r ∧
        lowerIntegral μ (fun y => φ (d.dist m y)) = {s | (φ r).lower s} ∧
        (∀ x, {s | (φ r).lower s} ⊆ lowerIntegral μ (fun y => φ (d.dist x y))) ∧
        ∀ y ∈ radialMinimizers μ d φ, ∀ z ∈ radialMinimizers μ d φ,
          d.dist y z ≤ r+r := by
  obtain ⟨hNe, hCompact⟩ := radialMinimizers_nonempty_compact_of_onePoint_finite
    em μ hProb d hBorel φ hc h0 hn hm hStrict h1 hGrowth anchor hAt hProper
  obtain ⟨m, hmMin⟩ := hNe
  obtain ⟨G, hG, hStep⟩ := hGrowth
  let hFin := radial_finiteValue_everywhere_of_growth μ d φ hn hm hG hStep anchor hAt
  obtain ⟨r, hr, hInv, hDiameter⟩ := radialMinimizers_exists_common_diameter_radius
    em μ hProb d hBorel φ hc h0 hn hm hStrict h1 hFin m hmMin
  have hValue : lowerIntegral μ (fun y => φ (d.dist m y)) = {s | (φ r).lower s} := by
    rw [finiteValue_lower em μ (fun y => hn _ (d.nonnegative m y)) (hFin m)]
    exact congrArg (fun v : C => {s | v.lower s}) hInv.symm
  refine ⟨hCompact, m, hmMin, r, hr, hValue, ?_, hDiameter⟩
  intro x
  rw [← hValue]
  exact hmMin x

/-- The same population theorem with monotonicity and positivity at one
derived from the native admissible-loss assumptions. No represented
integrability, selected inverse, or selected minimizer is assumed. -/
theorem radialMinimizers_population_theorem
    (em : ∀ P : Prop, P ∨ ¬ P) (μ : CutMeasure X) (hProb : μ.total = 1)
    (d : DistanceData C X)
    (hBorel : ∀ U : Set X, @IsOpen X (cutDistanceTopology d) U → MeasurableSet U)
    (φ : C → C) (hc : HasNonnegativeCutChordConvexity φ) (h0 : φ 0 = 0)
    (hn : ∀ t, 0 ≤ t → 0 ≤ φ t)
    (hStrict : ∀ a b, 0 ≤ a → HasPositiveLowerBound (b-a) →
      HasPositiveLowerBound (φ b-φ a))
    (hGrowth : HasFiniteCutStepGrowth φ 1)
    (anchor : X) (hAt : HasFiniteValue μ (fun y => φ (d.dist anchor y)))
    (hProper : ∀ n, HasFiniteCutOpenSubcovers.{u,u} d (cutIntegerClosedBall d anchor n)) :
    HasFiniteCutOpenSubcovers.{u,u} d (radialMinimizers μ d φ) ∧
      ∃ m ∈ radialMinimizers μ d φ, ∃ r : C, 0 ≤ r ∧
        lowerIntegral μ (fun y => φ (d.dist m y)) = {s | (φ r).lower s} ∧
        (∀ x, {s | (φ r).lower s} ⊆ lowerIntegral μ (fun y => φ (d.dist x y))) ∧
        ∀ y ∈ radialMinimizers μ d φ, ∀ z ∈ radialMinimizers μ d φ,
          d.dist y z ≤ r+r := by
  have hm := cutLoss_monotone_of_convex_zero_of_em hc h0 hn em
  have hOne : HasPositiveLowerBound (1 : C) :=
    ofBase_hasPositiveLowerBound ConstructiveRational.zero_lt_fraction_one
  have h1 : HasPositiveLowerBound (φ 1) := by
    have H := hStrict 0 1 le_rfl (by simpa only [sub_zero] using hOne)
    simpa only [h0, sub_zero] using H
  exact radialMinimizers_nonempty_compact_diameter_of_onePoint_finite
    em μ hProb d hBorel φ hc h0 hn hm hStrict h1 hGrowth anchor hAt hProper

/-- The actual set of pairwise distances, with no selected pair. -/
def cutPairDistances (d : DistanceData C X) (S : Set X) : Set C :=
  {v | ∃ x ∈ S, ∃ y ∈ S, v = d.dist x y}

theorem cutPairDistances_nonempty (d : DistanceData C X) {S : Set X}
    (hS : S.Nonempty) : ∃ v, v ∈ cutPairDistances d S := by
  obtain ⟨x, hx⟩ := hS
  exact ⟨d.dist x x, x, hx, x, hx, rfl⟩

theorem cutPairDistances_bounded (d : DistanceData C X) {S : Set X}
    (hB : ∃ B : C, ∀ x ∈ S, ∀ y ∈ S, d.dist x y ≤ B) :
    ∃ B : C, ∀ v, v ∈ cutPairDistances d S → v ≤ B := by
  obtain ⟨B, hB⟩ := hB
  refine ⟨B, ?_⟩
  rintro v ⟨x, hx, y, hy, rfl⟩
  exact hB x hx y hy

/-- A nonempty bounded set has an actual cut diameter, constructed from
the union of lower rational predicates of all its pairwise distances. -/
def cutSetDiameter (em : ∀ P : Prop, P ∨ ¬ P) (d : DistanceData C X)
    (S : Set X) (hS : S.Nonempty)
    (hB : ∃ B : C, ∀ x ∈ S, ∀ y ∈ S, d.dist x y ≤ B) : C :=
  cutSupOfBoundedEM em (fun v => v ∈ cutPairDistances d S)
    (cutPairDistances_nonempty d hS) (cutPairDistances_bounded d hB)

/-- The constructed diameter is the least upper bound in the native
cut order, not an externally supplied diameter operation. -/
theorem cutSetDiameter_isLUB (em : ∀ P : Prop, P ∨ ¬ P) (d : DistanceData C X)
    (S : Set X) (hS : S.Nonempty)
    (hB : ∃ B : C, ∀ x ∈ S, ∀ y ∈ S, d.dist x y ≤ B) :
    IsLUB (cutPairDistances d S) (cutSetDiameter em d S hS hB) := by
  have H := cutSupOfBoundedEM_spec em (fun v => v ∈ cutPairDistances d S)
    (cutPairDistances_nonempty d hS) (cutPairDistances_bounded d hB)
  exact ⟨fun _ h => H.1 _ h, fun _ h => H.2 _ (fun _ hv => h hv)⟩

/-- The diagonal pair gives nonnegativity of the constructed diameter. -/
theorem cutSetDiameter_nonnegative (em : ∀ P : Prop, P ∨ ¬ P) (d : DistanceData C X)
    (S : Set X) (hS : S.Nonempty)
    (hB : ∃ B : C, ∀ x ∈ S, ∀ y ∈ S, d.dist x y ≤ B) :
    0 ≤ cutSetDiameter em d S hS hB := by
  obtain ⟨x, hx⟩ := hS
  have H := (cutSetDiameter_isLUB em d S ⟨x, hx⟩ hB).1
    (show d.dist x x ∈ cutPairDistances d S from ⟨x, hx, x, hx, rfl⟩)
  rwa [(d.eq_zero_iff x x).mpr rfl] at H

/-- An attained global minimum is the genuine greatest lower bound of
all finite objective values. -/
theorem finiteRadialObjective_isGLB_at_minimizer
    (em : ∀ P : Prop, P ∨ ¬ P) (μ : CutMeasure X)
    (d : DistanceData C X) (φ : C → C)
    (hn : ∀ t, 0 ≤ t → 0 ≤ φ t)
    (hFin : ∀ x, HasFiniteValue μ (fun y => φ (d.dist x y)))
    (m : X) (hmMin : m ∈ radialMinimizers μ d φ) :
    IsGLB (Set.range (finiteRadialObjective em μ d φ hn hFin))
      (finiteRadialObjective em μ d φ hn hFin m) := by
  have hMin : IsCutMinOn (finiteRadialObjective em μ d φ hn hFin) univ m := by
    rw [radialMinimizers_eq_finiteArgmin em μ d φ hn hFin] at hmMin
    exact hmMin
  refine ⟨?_, ?_⟩
  · rintro v ⟨x, rfl⟩
    exact hMin.2 x trivial
  · intro b hb
    exact hb ⟨m, rfl⟩

/-- The literal native infimum-and-diameter endpoint: both order extrema
are certified by `IsGLB`/`IsLUB`, and the diameter is bounded by twice the
constructed inverse of the attained infimum. -/
theorem radialMinimizers_population_infimum_diameter
    (em : ∀ P : Prop, P ∨ ¬ P) (μ : CutMeasure X) (hProb : μ.total = 1)
    (d : DistanceData C X)
    (hBorel : ∀ U : Set X, @IsOpen X (cutDistanceTopology d) U → MeasurableSet U)
    (φ : C → C) (hc : HasNonnegativeCutChordConvexity φ) (h0 : φ 0 = 0)
    (hn : ∀ t, 0 ≤ t → 0 ≤ φ t)
    (hStrict : ∀ a b, 0 ≤ a → HasPositiveLowerBound (b-a) →
      HasPositiveLowerBound (φ b-φ a))
    (hGrowth : HasFiniteCutStepGrowth φ 1)
    (anchor : X) (hAt : HasFiniteValue μ (fun y => φ (d.dist anchor y)))
    (hProper : ∀ n, HasFiniteCutOpenSubcovers.{u,u} d (cutIntegerClosedBall d anchor n)) :
    HasFiniteCutOpenSubcovers.{u,u} d (radialMinimizers μ d φ) ∧
      ∃ hFin : ∀ x, HasFiniteValue μ (fun y => φ (d.dist x y)),
        ∃ m ∈ radialMinimizers μ d φ, ∃ r : C, 0 ≤ r ∧
          φ r = finiteRadialObjective em μ d φ hn hFin m ∧
          IsGLB (Set.range (finiteRadialObjective em μ d φ hn hFin))
            (finiteRadialObjective em μ d φ hn hFin m) ∧
          ∃ D : C, IsLUB (cutPairDistances d (radialMinimizers μ d φ)) D ∧
            D ≤ r+r := by
  have hm := cutLoss_monotone_of_convex_zero_of_em hc h0 hn em
  have hOne : HasPositiveLowerBound (1 : C) :=
    ofBase_hasPositiveLowerBound ConstructiveRational.zero_lt_fraction_one
  have h1 : HasPositiveLowerBound (φ 1) := by
    have H := hStrict 0 1 le_rfl (by simpa only [sub_zero] using hOne)
    simpa only [h0, sub_zero] using H
  obtain ⟨hNe, hCompact⟩ := radialMinimizers_nonempty_compact_of_onePoint_finite
    em μ hProb d hBorel φ hc h0 hn hm hStrict h1 hGrowth anchor hAt hProper
  obtain ⟨m, hmMin⟩ := hNe
  obtain ⟨G, hG, hStep⟩ := hGrowth
  let hFin := radial_finiteValue_everywhere_of_growth μ d φ hn hm hG hStep anchor hAt
  obtain ⟨r, hr, hInv, hPair⟩ := radialMinimizers_exists_common_diameter_radius
    em μ hProb d hBorel φ hc h0 hn hm hStrict h1 hFin m hmMin
  let hBound : ∃ B : C, ∀ x ∈ radialMinimizers μ d φ,
      ∀ y ∈ radialMinimizers μ d φ, d.dist x y ≤ B := ⟨r+r, hPair⟩
  let D := cutSetDiameter em d (radialMinimizers μ d φ) ⟨m, hmMin⟩ hBound
  have hDiam := cutSetDiameter_isLUB em d (radialMinimizers μ d φ) ⟨m, hmMin⟩ hBound
  refine ⟨hCompact, hFin, m, hmMin, r, hr, hInv,
    finiteRadialObjective_isGLB_at_minimizer em μ d φ hn hFin m hmMin,
    D, hDiam, ?_⟩
  apply hDiam.2
  rintro v ⟨x, hx, y, hy, rfl⟩
  exact hPair x hx y hy

/-- The finite-somewhere form of the native population theorem. A
single existential anchor is eliminated in the proof; no base-point
selector is part of the mathematical data. -/
theorem radialMinimizers_population_of_finite_somewhere
    (em : ∀ P : Prop, P ∨ ¬ P) (μ : CutMeasure X) (hProb : μ.total = 1)
    (d : DistanceData C X)
    (hBorel : ∀ U : Set X, @IsOpen X (cutDistanceTopology d) U → MeasurableSet U)
    (hProper : ∀ anchor : X, ∀ n,
      HasFiniteCutOpenSubcovers.{u,u} d (cutIntegerClosedBall d anchor n))
    (φ : C → C) (hc : HasNonnegativeCutChordConvexity φ) (h0 : φ 0 = 0)
    (hn : ∀ t, 0 ≤ t → 0 ≤ φ t)
    (hStrict : ∀ a b, 0 ≤ a → HasPositiveLowerBound (b-a) →
      HasPositiveLowerBound (φ b-φ a))
    (hGrowth : HasFiniteCutStepGrowth φ 1)
    (hSome : ∃ anchor, HasFiniteValue μ (fun y => φ (d.dist anchor y))) :
    HasFiniteCutOpenSubcovers.{u,u} d (radialMinimizers μ d φ) ∧
      ∃ hFin : ∀ x, HasFiniteValue μ (fun y => φ (d.dist x y)),
        ∃ m ∈ radialMinimizers μ d φ, ∃ r : C, 0 ≤ r ∧
          φ r = finiteRadialObjective em μ d φ hn hFin m ∧
          IsGLB (Set.range (finiteRadialObjective em μ d φ hn hFin))
            (finiteRadialObjective em μ d φ hn hFin m) ∧
          ∃ D : C, IsLUB (cutPairDistances d (radialMinimizers μ d φ)) D ∧
            D ≤ r+r := by
  obtain ⟨anchor, hAt⟩ := hSome
  exact radialMinimizers_population_infimum_diameter
    em μ hProb d hBorel φ hc h0 hn hStrict hGrowth anchor hAt (hProper anchor)

end PhiMeans.ChoiceFree.ExtendedCutIntegral
