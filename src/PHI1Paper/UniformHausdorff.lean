module

public import PHI1Paper.CenteredHausdorff
public import PHI1Paper.UniformConsistency

@[expose] public section

/-! # Actual supremum sequence for the dominated-family theorem

This completes the scalar supremum formulation of UnifCons. The earlier
uniform relational result supplies convergence. Deterministic population
and finite-prefix empirical bounds define the supremum for every n+1.
-/
namespace PhiMeans.ChoiceFree.PHI1

open PHI1ACFree.CompactAnalysis
open Set BracketedReal ExtendedCutIntegral
set_option autoImplicit false
universe u v
local notation "C" => CutReal
local notation "Q" => ConstructiveRational
local notation "q" => (ofBase : Q → C)
private local instance (priority := 2000) : IsOrderedRing Q :=
  BracketedReal.orderedRingOfStrictLinearOrder
private local instance (priority := 2000) : NoMaxOrder Q :=
  ⟨fun a => ⟨a + 1, lt_add_of_pos_right a ConstructiveRational.zero_lt_fraction_one⟩⟩
private local instance : IsOrderedRing C := FiniteMeasurablePartition.cutOrderedRing

variable {X : Type u} [MeasurableSpace X]

/-- A common bounded ball contains all population minimizers of a compact
family dominated by one integrable finite-growth loss. No sample law is used. -/
theorem dominatedFamily_population_argmin_bounded (em : ∀ P : Prop, P ∨ ¬ P)
    (μ : CutMeasure X) (hProb : μ.total = 1) (d : DistanceData C X) (hBorel : BorelCompatible d)
    (Ψ : Set (C → C)) (ψ : C → C) (hψ : FiniteGrowthLoss ψ)
    (hΨ : ∀ φ ∈ Ψ, FiniteGrowthLoss φ) (hDom : ∀ φ ∈ Ψ, ∀ t, 0 ≤ t → φ t ≤ ψ t)
    (hSome : FiniteSomewhere μ d ψ) (hCompact : HasLossOpenSubcovers.{u} Ψ) (z : X) :
    ∃ B : C, ∀ φ : Ψ, ∀ x ∈ meanSet μ d φ.val, d.dist z x ≤ B := by
  let hFin := family_finiteAt em μ d Ψ ψ hψ hSome hDom
  let hFinψ := lemFinite_forward em μ d ψ hψ hSome
  let D := finiteObjective em μ d ψ hψ.admissible hFinψ z
  have hD : 0 ≤ D := finiteRadialObjective_nonnegative em μ d ψ hψ.admissible.nonnegative hFinψ z
  obtain ⟨a,ha,haΨ⟩ := lossCompact_nondegenerate Ψ (fun φ hφ => (hΨ φ hφ).admissible) hCompact
  have hAnchor (φ : Ψ) : finiteObjective em μ d φ.val (hΨ φ.val φ.property).admissible (hFin φ) z ≤ D :=
    familyObjective_le_envelope em μ d (hΨ φ.val φ.property).admissible hψ.admissible
      (hFin φ) hFinψ (hDom φ.val φ.property) z
  refine ⟨(1+cutRatio D a ha)+(1+cutRatio D a ha),fun φ x hx => ?_⟩
  have hφ := (hΨ φ.val φ.property).admissible
  change x ∈ radialMinimizers μ d φ.val at hx
  rw [radialMinimizers_eq_finiteArgmin em μ d φ.val hφ.nonnegative (hFin φ)] at hx
  have hMid := radial_finiteValue_pair_bound em μ hProb d hBorel φ.val hφ.convex hφ.nonnegative
    (hφ.monotone em) x z (hFin φ x) (hFin φ z)
  rw [d.symmetric z x]
  exact common_radius_of_midpoint em hφ ha (haΨ φ.val φ.property) hD (d.nonnegative x z) hMid
    ((hx.2 z trivial).trans (hAnchor φ)) (hAnchor φ)

/-- The family of actual one-sided Hausdorff distances is bounded at each
positive sample size, with a bound that may depend on the finite sample. -/
theorem dominatedHausdorff_familyBound (em : ∀ P : Prop, P ∨ ¬ P)
    (μ : CutMeasure X) (hProb : μ.total = 1) (d : DistanceData C X)
    (hBorel : BorelCompatible d) (hProper : ProperMetric d)
    (Ψ : Set (C → C)) (ψ : C → C) (hψ : FiniteGrowthLoss ψ)
    (hΨ : ∀ φ ∈ Ψ, FiniteGrowthLoss φ) (hDom : ∀ φ ∈ Ψ, ∀ t, 0 ≤ t → φ t ≤ ψ t)
    (hSome : FiniteSomewhere μ d ψ) (hCompact : HasLossOpenSubcovers.{u} Ψ) (sample : ℕ → X) (n : ℕ) :
    let A (φ : Ψ) := cutArgminSet (cutEmpiricalRadialCost d φ.val sample (n+1)) univ
    let B (φ : Ψ) := meanSet μ d φ.val
    let hA (φ : Ψ) := empirical_argmin_nonempty_compact_of_admissible em d hProper φ.val (hΨ φ.val φ.property).admissible sample (Nat.succ_pos n)
    let hB (φ : Ψ) := (familyMean_nonempty_compact em μ hProb d hBorel hProper Ψ ψ hψ hΨ hDom hSome φ).1
    ∃ M : C, ∀ φ, oneSidedHausdorff em d (A φ) (B φ) (hA φ).1 (hA φ).2 (hB φ) ≤ M := by
  let A (φ : Ψ) := cutArgminSet (cutEmpiricalRadialCost d φ.val sample (n+1)) univ
  let B (φ : Ψ) := meanSet μ d φ.val
  let hA (φ : Ψ) := empirical_argmin_nonempty_compact_of_admissible em d hProper φ.val (hΨ φ.val φ.property).admissible sample (Nat.succ_pos n)
  let hB (φ : Ψ) := (familyMean_nonempty_compact em μ hProb d hBorel hProper Ψ ψ hψ hΨ hDom hSome φ).1
  let z := sample 0
  obtain ⟨R,hR⟩ := dominatedFamily_population_argmin_bounded em μ hProb d hBorel Ψ ψ hψ hΨ hDom hSome hCompact z
  obtain ⟨S,hS⟩ := compactFamily_empirical_argmin_bounded em d Ψ (fun φ hφ => (hΨ φ hφ).admissible) hCompact z sample (Nat.succ_pos n)
  exact familyHausdorff_bounded_of_commonBalls em d A B hA hB z (q ((S+1 : ℕ) : Q)) R hS hR

/-- The actual supremum over losses for every positive prefix. -/
def dominatedHausdorffSup (em : ∀ P : Prop, P ∨ ¬ P)
    (μ : CutMeasure X) (hProb : μ.total = 1) (d : DistanceData C X)
    (hBorel : BorelCompatible d) (hProper : ProperMetric d)
    (Ψ : Set (C → C)) (hne : Ψ.Nonempty) (ψ : C → C) (hψ : FiniteGrowthLoss ψ)
    (hΨ : ∀ φ ∈ Ψ, FiniteGrowthLoss φ) (hDom : ∀ φ ∈ Ψ, ∀ t, 0 ≤ t → φ t ≤ ψ t)
    (hSome : FiniteSomewhere μ d ψ) (hCompact : HasLossOpenSubcovers.{u} Ψ) (sample : ℕ → X) (n : ℕ) : C :=
  familyHausdorffSup em d
    (fun φ : Ψ => cutArgminSet (cutEmpiricalRadialCost d φ.val sample (n+1)) univ)
    (fun φ : Ψ => meanSet μ d φ.val)
    (fun φ => empirical_argmin_nonempty_compact_of_admissible em d hProper φ.val (hΨ φ.val φ.property).admissible sample (Nat.succ_pos n))
    (fun φ => (familyMean_nonempty_compact em μ hProb d hBorel hProper Ψ ψ hψ hΨ hDom hSome φ).1)
    (by obtain ⟨φ,hφ⟩ := hne; exact ⟨⟨φ,hφ⟩⟩)
    (dominatedHausdorff_familyBound em μ hProb d hBorel hProper Ψ ψ hψ hΨ hDom hSome hCompact sample n)

theorem dominatedHausdorffSup_isLUB (em : ∀ P : Prop, P ∨ ¬ P)
    (μ : CutMeasure X) (hProb : μ.total = 1) (d : DistanceData C X)
    (hBorel : BorelCompatible d) (hProper : ProperMetric d)
    (Ψ : Set (C → C)) (hne : Ψ.Nonempty) (ψ : C → C) (hψ : FiniteGrowthLoss ψ)
    (hΨ : ∀ φ ∈ Ψ, FiniteGrowthLoss φ) (hDom : ∀ φ ∈ Ψ, ∀ t, 0 ≤ t → φ t ≤ ψ t)
    (hSome : FiniteSomewhere μ d ψ) (hCompact : HasLossOpenSubcovers.{u} Ψ) (sample : ℕ → X) (n : ℕ) :
    let A (φ : Ψ) := cutArgminSet (cutEmpiricalRadialCost d φ.val sample (n+1)) univ
    let B (φ : Ψ) := meanSet μ d φ.val
    let hA (φ : Ψ) := empirical_argmin_nonempty_compact_of_admissible em d hProper φ.val (hΨ φ.val φ.property).admissible sample (Nat.succ_pos n)
    let hB (φ : Ψ) := (familyMean_nonempty_compact em μ hProb d hBorel hProper Ψ ψ hψ hΨ hDom hSome φ).1
    IsLUB (Set.range (fun φ => oneSidedHausdorff em d (A φ) (B φ) (hA φ).1 (hA φ).2 (hB φ)))
      (dominatedHausdorffSup em μ hProb d hBorel hProper Ψ hne ψ hψ hΨ hDom hSome hCompact sample n) := by
  apply familyHausdorffSup_isLUB

variable {Ω : Type v} [MeasurableSpace Ω]

/-- Literal supremum-distance convergence for the article's dominated
compact family theorem, with an actual scalar sequence at every n+1. -/
theorem UnifCons_Hausdorff (em : ∀ P : Prop, P ∨ ¬ P)
    (μ : CutMeasure X) (ν : CutMeasure Ω) (hProb : μ.total = 1)
    (hComplete : MeasureUniqueness.IsCompleteCutMeasure ν)
    (d : DistanceData C X) (hBorel : BorelCompatible d) (hProper : ProperMetric d)
    (Ψ : Set (C → C)) (hne : Ψ.Nonempty) (ψ : C → C) (hψ : FiniteGrowthLoss ψ)
    (hΨ : ∀ φ ∈ Ψ, FiniteGrowthLoss φ) (hDom : ∀ φ ∈ Ψ, ∀ t, 0 ≤ t → φ t ≤ ψ t)
    (hSome : FiniteSomewhere μ d ψ) (hCompact : HasLossOpenSubcovers.{u} Ψ)
    (hUnique : ∀ φ : Ψ, ∀ x ∈ meanSet μ d φ.val, ∀ y ∈ meanSet μ d φ.val, x = y)
    (T : ℕ → Ω → X) (hT : ∀ i, Measurable (T i))
    (hMap : ∀ i, ν.map (T i) (hT i) = μ)
    (hind : ∀ i j, i ≠ j → CutEventIndependent ν (hT i) (hT j)) :
    ∃ E : Set Ω, ∃ hE : MeasurableSet E, ν.value E hE = 0 ∧
      ∀ ω ∉ E, CutConvergesTo
        (fun n => dominatedHausdorffSup em μ hProb d hBorel hProper Ψ hne ψ hψ hΨ hDom hSome hCompact (fun i => T i ω) n) 0 := by
  obtain ⟨E,hE,h0E,hNear⟩ := UnifCons em μ ν hProb hComplete d hBorel hProper
    Ψ ψ hψ hΨ hDom hSome hCompact hUnique T hT hMap hind
  refine ⟨E,hE,h0E,fun ω hω => ?_⟩
  apply cutConvergesTo_iff_dist.mpr
  intro ε hε
  obtain ⟨N,hN⟩ := hNear ω hω ε hε
  refine ⟨N,fun n hn => ?_⟩
  let A (φ : Ψ) := cutArgminSet (cutEmpiricalRadialCost d φ.val (fun i => T i ω) (n+1)) univ
  let B (φ : Ψ) := meanSet μ d φ.val
  let hA (φ : Ψ) := empirical_argmin_nonempty_compact_of_admissible em d hProper φ.val (hΨ φ.val φ.property).admissible (fun i => T i ω) (Nat.succ_pos n)
  let hB (φ : Ψ) := (familyMean_nonempty_compact em μ hProb d hBorel hProper Ψ ψ hψ hΨ hDom hSome φ).1
  have hI : Nonempty Ψ := by obtain ⟨φ,hφ⟩ := hne; exact ⟨⟨φ,hφ⟩⟩
  let hBound := dominatedHausdorff_familyBound em μ hProb d hBorel hProper Ψ ψ hψ hΨ hDom hSome hCompact (fun i => T i ω) n
  have hNonnegative := familyHausdorffSup_nonnegative em d A B hA hB hI hBound
  have hClose : ∀ φ, ∀ x ∈ A φ, ∃ m ∈ B φ, d.dist x m ≤ q ε := by
    intro φ x hx
    obtain ⟨m,hm⟩ := hB φ
    exact ⟨m,hm,(hN (n+1) (hn.trans (Nat.le_succ n))).2 φ x hx m hm⟩
  have hSmall := familyHausdorffSup_le_of_near em d A B hA hB hI hBound hClose
  apply (cutDistanceData_dist_le_iff (ofBase_le_iff.mpr hε.le)).mpr
  refine ⟨?_,?_⟩
  · rw [_root_.zero_add]
    exact hSmall
  · exact hNonnegative.trans (le_add_of_nonneg_right (ofBase_le_iff.mpr hε.le))

end PhiMeans.ChoiceFree.PHI1
