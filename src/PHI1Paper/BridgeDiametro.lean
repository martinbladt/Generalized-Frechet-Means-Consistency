module

public import PHI1Paper.BridgeMetric

@[expose] public section

/-! # Theorem 4.3 (`diametro`) for Mathlib metric spaces and measures

The theorem of the archive is stated for distance data and measures valued in the cut reals.
Here it is stated and proved for a proper Mathlib metric space `X`, a Mathlib probability
measure `P` on its Borel sets and a loss `φ : ℝ → ℝ` of the class `Φ_ex`.  The proof applies
the archive theorem `PHI1.diametro` through the dictionary of `BridgeReal`, `BridgeMeasure` and
`BridgeMetric`; the only extra assumption over the archive is the law of excluded middle,
which Mathlib's `Classical.em` supplies.
-/

universe u

namespace PHI1Paper.Bridge

open PhiMeans.ChoiceFree PhiMeans.ChoiceFree.PHI1 PhiMeans.ChoiceFree.ExtendedCutIntegral
  PHI1ACFree.CompactAnalysis MeasureTheory Set Metric
open PhiMeans.ChoiceFree.BracketedReal (ofBase HasPositiveLowerBound)

variable {X : Type u} [MetricSpace X] [MeasurableSpace X] [OpensMeasurableSpace X]

/-- The radial population objective `x ↦ ∫ φ(d(x,y)) dP(y)`, with values in `[0,∞]`. -/
noncomputable def radialL (P : Measure X) (φ : ℝ → ℝ) (x : X) : ENNReal :=
  ∫⁻ y, ENNReal.ofReal (φ (dist x y)) ∂P

/-- The population `φ`-mean set: the minimisers of the radial objective. -/
def meanSetR (P : Measure X) (φ : ℝ → ℝ) : Set X :=
  {x | ∀ z, radialL P φ x ≤ radialL P φ z}

variable (P : Measure X) [IsProbabilityMeasure P] {φ : ℝ → ℝ}

theorem cutFun_dist_nonneg (hφ : FiniteGrowthLossR φ) (p y : X) :
    0 ≤ cutFun φ ((cutDist X).dist p y) :=
  hφ.finiteGrowthLoss.admissible.nonnegative _ ((cutDist X).nonnegative p y)

theorem toReal_cutFun_dist (p y : X) :
    toReal (cutFun φ ((cutDist X).dist p y)) = φ (dist p y) := by
  rw [toReal_cutFun, cutDist_dist, toReal_ofReal]

theorem finiteAt_iff (hφ : FiniteGrowthLossR φ) (p : X) :
    FiniteAt (cutMeasureOf P) (cutDist X) (cutFun φ) p ↔ radialL P φ p ≠ ⊤ := by
  unfold FiniteAt
  rw [hasFiniteValue_iff P (cutFun_dist_nonneg hφ p)]
  simp only [toReal_cutFun_dist]
  rfl

theorem meanSet_eq (hφ : FiniteGrowthLossR φ)
    (hFin : ∀ x, FiniteAt (cutMeasureOf P) (cutDist X) (cutFun φ) x) :
    meanSet (cutMeasureOf P) (cutDist X) (cutFun φ) = meanSetR P φ := by
  have hL : ∀ x, radialL P φ x ≠ ⊤ := fun x => (finiteAt_iff P hφ x).mp (hFin x)
  have hn : ∀ t, 0 ≤ t → 0 ≤ cutFun φ t := hφ.finiteGrowthLoss.admissible.nonnegative
  change radialMinimizers (cutMeasureOf P) (cutDist X) (cutFun φ) = meanSetR P φ
  rw [radialMinimizers_eq_finiteArgmin Classical.em (cutMeasureOf P) (cutDist X) (cutFun φ) hn hFin]
  have key : ∀ x, toReal (finiteRadialObjective Classical.em (cutMeasureOf P) (cutDist X)
      (cutFun φ) hn hFin x) = (radialL P φ x).toReal := by
    intro x
    unfold finiteRadialObjective
    rw [toReal_finiteValue P Classical.em (fun y => hn _ ((cutDist X).nonnegative x y)) (hFin x)]
    simp only [toReal_cutFun_dist]
    rfl
  ext x
  constructor
  · rintro ⟨-, h⟩ z
    have := h z (mem_univ z)
    rw [← toReal_le, key, key] at this
    exact (ENNReal.toReal_le_toReal (hL x) (hL z)).mp this
  · intro h
    refine ⟨mem_univ x, fun z _ => ?_⟩
    rw [← toReal_le, key, key]
    exact (ENNReal.toReal_le_toReal (hL x) (hL z)).mpr (h z)

/-- **Theorem 4.3** for Mathlib metric spaces.  If `X` is proper, `P` is a Borel probability
measure, `φ ∈ Φ_ex` and the radial objective is finite at one point, then it is finite
everywhere, the mean set is non-empty and compact, and its diameter is at most `2 r` where
`φ r` is the minimal value of the objective. -/
theorem diametro_mathlib [ProperSpace X] (hφ : FiniteGrowthLossR φ)
    (hSome : ∃ p, radialL P φ p ≠ ⊤) :
    (∀ x, radialL P φ x ≠ ⊤) ∧ IsCompact (meanSetR P φ) ∧ (meanSetR P φ).Nonempty ∧
      ∃ m ∈ meanSetR P φ, ∃ r : ℝ, 0 ≤ r ∧ φ r = (radialL P φ m).toReal ∧
        (∀ z, (radialL P φ m).toReal ≤ (radialL P φ z).toReal) ∧
        ∀ x ∈ meanSetR P φ, ∀ y ∈ meanSetR P φ, dist x y ≤ 2 * r := by
  have hSome' : FiniteSomewhere (cutMeasureOf P) (cutDist X) (cutFun φ) := by
    obtain ⟨p, hp⟩ := hSome
    exact ⟨p, (finiteAt_iff P hφ p).mpr hp⟩
  obtain ⟨hcov, hFin, m, hm, r, hr0, hφr, hglb, D, hD, hDle⟩ :=
    diametro Classical.em (cutMeasureOf P) (cutMeasureOf_total P) (cutDist X)
      borelCompatible properMetric (cutFun φ) hφ.finiteGrowthLoss hSome'
  have hL : ∀ x, radialL P φ x ≠ ⊤ := fun x => (finiteAt_iff P hφ x).mp (hFin x)
  have heq := meanSet_eq P hφ hFin
  rw [heq] at hcov hm hD
  have hn : ∀ t, 0 ≤ t → 0 ≤ cutFun φ t := hφ.finiteGrowthLoss.admissible.nonnegative
  have key : ∀ x, toReal (finiteRadialObjective Classical.em (cutMeasureOf P) (cutDist X)
      (cutFun φ) hn hFin x) = (radialL P φ x).toReal := by
    intro x
    unfold finiteRadialObjective
    rw [toReal_finiteValue P Classical.em (fun y => hn _ ((cutDist X).nonnegative x y)) (hFin x)]
    simp only [toReal_cutFun_dist]
    rfl
  refine ⟨hL, isCompact_of_hasFiniteCutOpenSubcovers hcov, ⟨m, hm⟩, m, hm, toReal r,
    toReal_nonneg hr0, ?_, fun z => (ENNReal.toReal_le_toReal (hL m) (hL z)).mpr (hm z), ?_⟩
  · have := congrArg toReal hφr
    rw [toReal_cutFun] at this
    rw [this]
    exact key m
  · intro x hx y hy
    have h1 : (cutDist X).dist x y ≤ D := hD.1 ⟨x, hx, y, hy, rfl⟩
    have h2 := (toReal_le.mpr (h1.trans hDle))
    rw [toReal_add, cutDist_dist, toReal_ofReal] at h2
    linarith

end PHI1Paper.Bridge
