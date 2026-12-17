module

public import PHI1Paper.BridgeDiametro
public import PHI1Paper.FixedHausdorff
public import PHI1Paper.UniformConsistency
public import PHI1ACFree.Native.ChoiceFreeCutDistance
public import Mathlib.Probability.Independence.Basic
public import Mathlib.MeasureTheory.Measure.NullMeasurable

@[expose] public section

/-! # Almost sure Hausdorff consistency for Mathlib probability spaces

The archive theorem `PHI1.Cons_Hausdorff_of_complete` is transported to Mathlib's measures:
the sample is a sequence of pairwise independent random variables `T k : Ω → X` on a complete
probability space, each with law `P`.  The conclusion says that, almost surely, the empirical
mean sets of the first `n+1` observations eventually lie in every `ε`-neighbourhood of the
population mean set.  The empirical mean sets and the population mean set are non-empty and
compact.
-/

universe u v

namespace PHI1Paper.Bridge

open PhiMeans.ChoiceFree PhiMeans.ChoiceFree.PHI1 PhiMeans.ChoiceFree.ExtendedCutIntegral
  PHI1ACFree.CompactAnalysis MeasureTheory Set Metric
open PhiMeans.ChoiceFree.BracketedReal (ofBase HasPositiveLowerBound)
open ProbabilityTheory

section dictionary

variable {Ω : Type v} [MeasurableSpace Ω]

theorem cutMeasure_ext {Y : Type*} [MeasurableSpace Y] {μ ν : CutMeasure Y}
    (h : ∀ s hs, μ.value s hs = ν.value s hs) : μ = ν := by
  cases μ; cases ν
  simp only [FiniteOrderedMeasure.mk.injEq]
  funext s hs
  exact h s hs

variable (ν : Measure Ω) [IsProbabilityMeasure ν]

theorem cutMeasureOf_map {X : Type u} [MeasurableSpace X] (P : Measure X) [IsProbabilityMeasure P]
    {T : Ω → X} (hT : Measurable T) (hMap : ν.map T = P) :
    (cutMeasureOf ν).map T hT = cutMeasureOf P := by
  apply cutMeasure_ext
  intro s hs
  change ofReal (ν.real (T ⁻¹' s)) = ofReal (P.real s)
  rw [← hMap, measureReal_def, measureReal_def, Measure.map_apply hT hs]

theorem cutEventIndependent_of_indepFun {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    {T : Ω → X} {U : Ω → Y} (hT : Measurable T) (hU : Measurable U) (h : IndepFun T U ν) :
    CutEventIndependent (cutMeasureOf ν) hT hU := by
  intro E hE F hF hEF
  change ofReal (ν.real (T ⁻¹' E ∩ U ⁻¹' F)) = ofReal (ν.real (T ⁻¹' E)) * ofReal (ν.real (U ⁻¹' F))
  rw [← ofReal_mul]
  congr 1
  rw [measureReal_def, measureReal_def, measureReal_def, h.measure_inter_preimage_eq_mul E F hE hF,
    ENNReal.toReal_mul]

theorem isCompleteCutMeasure_of_isComplete [ν.IsComplete] :
    MeasureUniqueness.IsCompleteCutMeasure (cutMeasureOf ν) := by
  intro E hE hz B hB
  have h0 : ν.real E = 0 := by
    have : ofReal (ν.real E) = ofReal 0 := by rw [ofReal_zero]; exact hz
    exact ofReal_injective this
  have h1 : ν E = 0 := (measureReal_eq_zero_iff).mp h0
  exact measurableSet_of_null (measure_mono_null hB h1)

end dictionary

section empirical

variable {X : Type u} [MetricSpace X]

/-- The empirical mean set of the first `m` observations of the sequence `s`. -/
def empMeanSet (φ : ℝ → ℝ) (s : ℕ → X) (m : ℕ) : Set X :=
  {x | ∀ z, ∑ i ∈ Finset.range m, φ (dist x (s i)) ≤ ∑ i ∈ Finset.range m, φ (dist z (s i))}

theorem toReal_partialSum (g : ℕ → CutReal) (n : ℕ) :
    toReal (partialSum g n) = ∑ i ∈ Finset.range n, toReal (g i) := by
  induction n with
  | zero => simp [partialSum, toReal_zero]
  | succ n ih => rw [partialSum, toReal_add, ih, Finset.sum_range_succ]

theorem qr_fieldInverse_natCast_pos {m : ℕ} (hm : 0 < m) :
    0 < qr (fieldInverse (m : ConstructiveRational)) := by
  have hm0 : (m : ConstructiveRational) ≠ 0 := by
    intro h
    have := congrArg qr h
    rw [qr_natCast, qr_zero] at this
    exact absurd this (by exact_mod_cast hm.ne')
  have h1 : fieldInverse (m : ConstructiveRational) * m = 1 := by
    unfold fieldInverse
    exact inv_mul_cancel₀ hm0
  have h2 := congrArg qr h1
  rw [qr_mul, qr_natCast, qr_one] at h2
  have hmpos : (0 : ℝ) < m := by exact_mod_cast hm
  by_contra hneg
  rw [not_lt] at hneg
  nlinarith

variable [MeasurableSpace X] [OpensMeasurableSpace X] {φ : ℝ → ℝ}

theorem argmin_eq_empMeanSet (s : ℕ → X) {m : ℕ} (hm : 0 < m) :
    cutArgminSet (cutEmpiricalRadialCost (cutDist X) (cutFun φ) s m) univ = empMeanSet φ s m := by
  have key : ∀ x, toReal (cutEmpiricalRadialCost (cutDist X) (cutFun φ) s m x) =
      (∑ i ∈ Finset.range m, φ (dist x (s i))) * qr (fieldInverse (m : ConstructiveRational)) := by
    intro x
    unfold cutEmpiricalRadialCost cutAverage
    rw [toReal_mul, toReal_partialSum, toReal_ofBase]
    congr 1
    exact Finset.sum_congr rfl (fun i _ => toReal_cutFun_dist x (s i))
  have hc := qr_fieldInverse_natCast_pos hm
  ext x
  simp only [cutArgminSet, IsCutMinOn, mem_univ, true_and, mem_setOf_eq, empMeanSet]
  refine forall_congr' fun z => ?_
  rw [true_imp_iff, ← toReal_le, key, key]
  exact mul_le_mul_iff_left₀ hc

end empirical

section main

variable {X : Type u} [MetricSpace X] [MeasurableSpace X] [OpensMeasurableSpace X] [ProperSpace X]
  {Ω : Type v} [MeasurableSpace Ω] {φ : ℝ → ℝ}

/-- **Almost sure Hausdorff consistency** (Theorem `Cons_Hausdorff` of the archive) for Mathlib
measures.  `T k : Ω → X` are pairwise independent random variables with law `P` on a complete
probability space.  Almost surely the empirical mean sets of the first `n+1` observations lie
eventually in every `ε`-neighbourhood of the population mean set; all these mean sets are
non-empty and compact. -/
theorem consistency_mathlib (P : Measure X) [IsProbabilityMeasure P] (hφ : FiniteGrowthLossR φ)
    (hSome : ∃ p, radialL P φ p ≠ ⊤)
    (ν : Measure Ω) [IsProbabilityMeasure ν] [ν.IsComplete]
    (T : ℕ → Ω → X) (hT : ∀ k, Measurable (T k)) (hMap : ∀ k, ν.map (T k) = P)
    (hind : ∀ i j, i ≠ j → IndepFun (T i) (T j) ν) :
    (meanSetR P φ).Nonempty ∧ IsCompact (meanSetR P φ) ∧
    (∀ ω n, (empMeanSet φ (fun i => T i ω) (n + 1)).Nonempty ∧
        IsCompact (empMeanSet φ (fun i => T i ω) (n + 1))) ∧
    ∀ᵐ ω ∂ν, ∀ ε > 0, ∃ N : ℕ, ∀ n ≥ N, ∀ x ∈ empMeanSet φ (fun i => T i ω) (n + 1),
      ∃ y ∈ meanSetR P φ, dist x y < ε := by
  have hSome' : FiniteSomewhere (cutMeasureOf P) (cutDist X) (cutFun φ) := by
    obtain ⟨p, hp⟩ := hSome
    exact ⟨p, (finiteAt_iff P hφ p).mpr hp⟩
  have hFin : ∀ x, FiniteAt (cutMeasureOf P) (cutDist X) (cutFun φ) x :=
    fun x => (finiteAt_iff P hφ x).mpr ((diametro_mathlib P hφ hSome).1 x)
  have heq := meanSet_eq P hφ hFin
  have hMap' : ∀ k, (cutMeasureOf ν).map (T k) (hT k) = cutMeasureOf P :=
    fun k => cutMeasureOf_map ν P (hT k) (hMap k)
  have hind' : ∀ i j, i ≠ j → CutEventIndependent (cutMeasureOf ν) (hT i) (hT j) :=
    fun i j hij => cutEventIndependent_of_indepFun ν (hT i) (hT j) (hind i j hij)
  obtain ⟨hB, hBc, hA, E, hE, hE0, hconv⟩ :=
    Cons_Hausdorff_of_complete Classical.em (cutMeasureOf P) (cutMeasureOf ν)
      (cutMeasureOf_total P) (isCompleteCutMeasure_of_isComplete ν) (cutDist X)
      borelCompatible properMetric (cutFun φ) hφ.finiteGrowthLoss hSome' T hT hMap' hind'
  have hnull : ν E = 0 := by
    have h0 : ν.real E = 0 := ofReal_injective (by rw [ofReal_zero]; exact hE0)
    exact (measureReal_eq_zero_iff).mp h0
  have hae : ∀ᵐ ω ∂ν, ω ∉ E :=
    ae_iff.mpr (measure_mono_null (fun ω h => by simpa using h) hnull)
  have hemp : ∀ ω n, cutArgminSet (cutEmpiricalRadialCost (cutDist X) (cutFun φ)
      (fun i => T i ω) (n + 1)) univ = empMeanSet φ (fun i => T i ω) (n + 1) :=
    fun ω n => argmin_eq_empMeanSet _ (Nat.succ_pos n)
  have hfinal : ∀ᵐ ω ∂ν, ∀ ε > 0, ∃ N : ℕ, ∀ n ≥ N, ∀ x ∈ empMeanSet φ (fun i => T i ω) (n + 1),
      ∃ y ∈ meanSet (cutMeasureOf P) (cutDist X) (cutFun φ), dist x y < ε := by
    refine hae.mono fun ω hω ε hε => ?_
    obtain ⟨r, hr0, hrε⟩ := exists_pos_qr_lt (half_pos hε)
    obtain ⟨N, hN⟩ := hconv ω hω r hr0
    refine ⟨N, fun n hn x hx => ?_⟩
    have hx' : x ∈ cutArgminSet (cutEmpiricalRadialCost (cutDist X) (cutFun φ)
        (fun i => T i ω) (n + 1)) univ := by rw [hemp]; exact hx
    have h1 := (oneSidedHausdorff_isLUB Classical.em (cutDist X) _ _ (hA ω n).1 (hA ω n).2 hB).1
      ⟨x, hx', rfl⟩
    have h3 : pointSetDistance Classical.em (cutDist X) x _ hB ≤ ofBase r := by
      have := h1.trans (hN n hn).1
      rwa [zero_add] at this
    have h4 := toReal_le.mpr h3
    rw [toReal_ofBase] at h4
    by_contra hcon0
    have hcon : ∀ y ∈ meanSet (cutMeasureOf P) (cutDist X) (cutFun φ), ε ≤ dist x y :=
      fun y hy => not_lt.mp (fun h => hcon0 ⟨y, hy, h⟩)
    have hlow : ofReal ε ≤ pointSetDistance Classical.em (cutDist X) x _ hB :=
      (pointSetDistance_isGLB Classical.em (cutDist X) x _ hB).2 (by
        rintro t ⟨y, hy, rfl⟩
        exact ofReal_le.mpr (hcon y hy))
    have h5 := toReal_le.mpr hlow
    rw [toReal_ofReal] at h5
    linarith
  rw [heq] at hfinal
  refine ⟨heq ▸ hB, heq ▸ isCompact_of_hasFiniteCutOpenSubcovers hBc, fun ω n => ?_, hfinal⟩
  have h : (cutArgminSet (cutEmpiricalRadialCost (cutDist X) (cutFun φ)
      (fun i => T i ω) (n + 1)) univ).Nonempty ∧
      HasFiniteCutOpenSubcovers.{u, u} (cutDist X) (cutArgminSet (cutEmpiricalRadialCost
      (cutDist X) (cutFun φ) (fun i => T i ω) (n + 1)) univ) := hA ω n
  rw [hemp] at h
  exact ⟨h.1, isCompact_of_hasFiniteCutOpenSubcovers h.2⟩

end main

section uniform

variable {X : Type u} [MetricSpace X] [MeasurableSpace X] [OpensMeasurableSpace X] [ProperSpace X]
  {Ω : Type v} [MeasurableSpace Ω]

/-- Closeness of two losses on the window `[0,B]`. -/
def LossWindowCloseR (φ θ : ℝ → ℝ) (B r : ℝ) : Prop :=
  ∀ t, 0 ≤ t → t ≤ B → |φ t - θ t| ≤ r

/-- Relatively open sets of a family of losses in the compact-open topology on `[0,∞)`. -/
def IsLossWindowOpenInR (Ψ U : Set (ℝ → ℝ)) : Prop :=
  ∀ φ ∈ Ψ, φ ∈ U → ∃ B : ℝ, 0 ≤ B ∧ ∃ r : ℝ, 0 < r ∧
    ∀ θ ∈ Ψ, LossWindowCloseR θ φ B r → θ ∈ U

/-- Compactness of a family of losses, as finite subcovers of relatively open covers (indexed
in universe `w`).  It is the transcription to `ℝ → ℝ` of the archive's `HasLossOpenSubcovers`. -/
def HasLossOpenSubcoversR.{w} (Ψ : Set (ℝ → ℝ)) : Prop :=
  ∀ (I : Type w) (U : I → Set (ℝ → ℝ)), (∀ i, IsLossWindowOpenInR Ψ (U i)) →
    (∀ φ ∈ Ψ, ∃ i, φ ∈ U i) → ∃ L : List I, ∀ φ ∈ Ψ, ∃ i ∈ L, φ ∈ U i

theorem ofBase_nonneg' (r : ConstructiveRational) (hr : 0 < r) : (0 : CutReal) ≤ ofBase r := by
  apply nonneg_of_toReal_nonneg
  rw [toReal_ofBase, ← qr_zero]
  exact qr_le.mpr hr.le

theorem qr_pos' {r : ConstructiveRational} (hr : 0 < r) : 0 < qr r := by
  rw [← qr_zero]; exact qr_lt.mpr hr

theorem hasLossOpenSubcovers_cutFun.{w} {Ψ : Set (ℝ → ℝ)} (h : HasLossOpenSubcoversR.{w} Ψ) :
    HasLossOpenSubcovers.{w} (cutFun '' Ψ) := by
  intro I U hU hcov
  have hmain := h I (fun i => {φ | cutFun φ ∈ U i}) ?_ ?_
  · obtain ⟨L, hL⟩ := hmain
    refine ⟨L, fun θ hθ => ?_⟩
    obtain ⟨φ, hφ, rfl⟩ := hθ
    exact hL φ hφ
  · intro i φ hφ hφi
    obtain ⟨B, hB, r, hr, hcl⟩ := hU i (cutFun φ) ⟨φ, hφ, rfl⟩ hφi
    refine ⟨toReal B, toReal_nonneg hB, qr r, qr_pos' hr, fun θ hθ hclose => ?_⟩
    show cutFun θ ∈ U i
    refine hcl (cutFun θ) ⟨θ, hθ, rfl⟩ ?_
    intro t ht0 htB
    have hs0 := toReal_nonneg ht0
    have hsB : toReal t ≤ toReal B := toReal_le.mpr htB
    have habs := abs_le.mp (hclose (toReal t) hs0 hsB)
    refine (BracketedReal.cutDistanceData_dist_le_iff (ofBase_nonneg' r hr)).mpr ⟨?_, ?_⟩
    · apply toReal_le.mp
      rw [toReal_add, toReal_ofBase, toReal_cutFun, toReal_cutFun]
      linarith [habs.1, habs.2]
    · apply toReal_le.mp
      rw [toReal_add, toReal_ofBase, toReal_cutFun, toReal_cutFun]
      linarith [habs.1, habs.2]
  · intro φ hφ
    obtain ⟨i, hi⟩ := hcov (cutFun φ) ⟨φ, hφ, rfl⟩
    exact ⟨i, hi⟩

theorem radialL_mono {P : Measure X} {φ ψ : ℝ → ℝ} (h : ∀ t, 0 ≤ t → φ t ≤ ψ t) (x : X) :
    radialL P φ x ≤ radialL P ψ x :=
  lintegral_mono fun y => ENNReal.ofReal_le_ofReal (h _ dist_nonneg)

/-- **Uniform consistency** (the headline theorem of the paper, `UnifCons` of the archive) for
Mathlib measures.  Let `Ψ` be a family of losses of the class `Φ_ex`, dominated by a loss `ψ`
for which the radial objective of `P` is finite somewhere, compact in the compact-open topology,
and such that every `φ ∈ Ψ` has a unique population mean.  Then almost surely, for every
`ε > 0` the empirical mean sets of all `φ ∈ Ψ` are, from some sample size on and simultaneously
for all `φ ∈ Ψ`, within `ε` of the population mean. -/
theorem uniformConsistency_mathlib (P : Measure X) [IsProbabilityMeasure P]
    (Ψ : Set (ℝ → ℝ)) {ψ : ℝ → ℝ} (hψ : FiniteGrowthLossR ψ)
    (hΨ : ∀ φ ∈ Ψ, FiniteGrowthLossR φ) (hDom : ∀ φ ∈ Ψ, ∀ t, 0 ≤ t → φ t ≤ ψ t)
    (hSome : ∃ p, radialL P ψ p ≠ ⊤) (hCompact : HasLossOpenSubcoversR.{u} Ψ)
    (hUnique : ∀ φ ∈ Ψ, ∀ x ∈ meanSetR P φ, ∀ y ∈ meanSetR P φ, x = y)
    (ν : Measure Ω) [IsProbabilityMeasure ν] [ν.IsComplete]
    (T : ℕ → Ω → X) (hT : ∀ k, Measurable (T k)) (hMap : ∀ k, ν.map (T k) = P)
    (hind : ∀ i j, i ≠ j → IndepFun (T i) (T j) ν) :
    (∀ φ ∈ Ψ, (meanSetR P φ).Nonempty ∧ IsCompact (meanSetR P φ)) ∧
    ∀ᵐ ω ∂ν, ∀ ε > 0, ∃ N : ℕ, ∀ n ≥ N, ∀ φ ∈ Ψ,
      ∀ x ∈ empMeanSet φ (fun i => T i ω) (n + 1), ∀ y ∈ meanSetR P φ, dist x y < ε := by
  obtain ⟨p, hp⟩ := hSome
  have hfinφ : ∀ φ ∈ Ψ, ∀ x, radialL P φ x ≠ ⊤ := fun φ hφ x =>
    (diametro_mathlib P (hΨ φ hφ)
      ⟨p, ne_top_of_le_ne_top hp (radialL_mono (hDom φ hφ) p)⟩).1 x
  have hFinφ : ∀ φ ∈ Ψ, ∀ x, FiniteAt (cutMeasureOf P) (cutDist X) (cutFun φ) x :=
    fun φ hφ x => (finiteAt_iff P (hΨ φ hφ) x).mpr (hfinφ φ hφ x)
  have hΨ' : ∀ θ ∈ cutFun '' Ψ, FiniteGrowthLoss θ := by
    rintro _ ⟨φ, hφ, rfl⟩
    exact (hΨ φ hφ).finiteGrowthLoss
  have hDom' : ∀ θ ∈ cutFun '' Ψ, ∀ t, 0 ≤ t → θ t ≤ cutFun ψ t := by
    rintro _ ⟨φ, hφ, rfl⟩ t ht
    apply toReal_le.mp
    rw [toReal_cutFun, toReal_cutFun]
    exact hDom φ hφ _ (toReal_nonneg ht)
  have hSome' : FiniteSomewhere (cutMeasureOf P) (cutDist X) (cutFun ψ) :=
    ⟨p, (finiteAt_iff P hψ p).mpr hp⟩
  have hUnique' : ∀ θ : (cutFun '' Ψ : Set (CutReal → CutReal)),
      ∀ x ∈ meanSet (cutMeasureOf P) (cutDist X) θ.val,
      ∀ y ∈ meanSet (cutMeasureOf P) (cutDist X) θ.val, x = y := by
    rintro ⟨_, φ, hφ, rfl⟩ x hx y hy
    change x ∈ meanSet (cutMeasureOf P) (cutDist X) (cutFun φ) at hx
    change y ∈ meanSet (cutMeasureOf P) (cutDist X) (cutFun φ) at hy
    rw [meanSet_eq P (hΨ φ hφ) (hFinφ φ hφ)] at hx hy
    exact hUnique φ hφ x hx y hy
  have hMap' : ∀ k, (cutMeasureOf ν).map (T k) (hT k) = cutMeasureOf P :=
    fun k => cutMeasureOf_map ν P (hT k) (hMap k)
  have hind' : ∀ i j, i ≠ j → CutEventIndependent (cutMeasureOf ν) (hT i) (hT j) :=
    fun i j hij => cutEventIndependent_of_indepFun ν (hT i) (hT j) (hind i j hij)
  obtain ⟨E, hE, hE0, hNear⟩ :=
    UnifCons Classical.em (cutMeasureOf P) (cutMeasureOf ν) (cutMeasureOf_total P)
      (isCompleteCutMeasure_of_isComplete ν) (cutDist X) borelCompatible properMetric
      (cutFun '' Ψ) (cutFun ψ) hψ.finiteGrowthLoss hΨ' hDom' hSome'
      (hasLossOpenSubcovers_cutFun hCompact) hUnique' T hT hMap' hind'
  have hnull : ν E = 0 := by
    have h0 : ν.real E = 0 := ofReal_injective (by rw [ofReal_zero]; exact hE0)
    exact (measureReal_eq_zero_iff).mp h0
  have hae : ∀ᵐ ω ∂ν, ω ∉ E :=
    ae_iff.mpr (measure_mono_null (fun ω h => by simpa using h) hnull)
  refine ⟨fun φ hφ => ?_, hae.mono fun ω hω ε hε => ?_⟩
  · have hd := diametro_mathlib P (hΨ φ hφ)
      ⟨p, ne_top_of_le_ne_top hp (radialL_mono (hDom φ hφ) p)⟩
    exact ⟨hd.2.2.1, hd.2.1⟩
  · obtain ⟨r, hr0, hrε⟩ := exists_pos_qr_lt hε
    obtain ⟨N, hN⟩ := hNear ω hω r hr0
    refine ⟨N, fun n hn φ hφ x hx y hy => ?_⟩
    have hx' : x ∈ cutArgminSet (cutEmpiricalRadialCost (cutDist X) (cutFun φ)
        (fun i => T i ω) (n + 1)) univ := by
      rw [argmin_eq_empMeanSet _ (Nat.succ_pos n)]; exact hx
    have hy' : y ∈ meanSet (cutMeasureOf P) (cutDist X) (cutFun φ) := by
      rw [meanSet_eq P (hΨ φ hφ) (hFinφ φ hφ)]; exact hy
    have h := (hN (n + 1) (by omega)).2 ⟨cutFun φ, φ, hφ, rfl⟩ x hx' y hy'
    exact lt_of_le_of_lt (cutDist_le_ofBase.mp h) hrε

end uniform

end PHI1Paper.Bridge
