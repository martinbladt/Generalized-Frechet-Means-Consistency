module

public import PHI1Paper.RadialCompactLaw
public import PHI1Paper.Population
public import PHI1Paper.GlobalArgminConsistency

@[expose] public section

/-! # Global set-valued consistency from the actual sample law

The compact uniform law is proved from the supplied complete sampling law.
A deterministic midpoint estimate traps every global empirical approximate
minimizer in one compact integer ball. Population attainment, the compact
objective gap, and the target whole argmin set are all derived. No family
of empirical minimizers, representations, or exceptional events is selected.
-/

namespace PHI1Paper.FiniteValueLaw

open Set PhiMeans.ChoiceFree PhiMeans.ChoiceFree.BracketedReal
open PhiMeans.ChoiceFree.ExtendedCutIntegral PhiMeans.ChoiceFree.MeasureUniqueness
open PHI1ACFree.CompactAnalysis PhiMeans.ChoiceFree.PHI1
set_option autoImplicit false
local notation "C" => CutReal
local notation "Q" => ConstructiveRational
local notation "q" => (ofBase : Q → C)
private local instance (priority := 2000) : IsOrderedRing Q :=
  BracketedReal.orderedRingOfStrictLinearOrder
private local instance (priority := 2000) : NoMaxOrder Q :=
  ⟨fun a => ⟨a + 1, lt_add_of_pos_right a ConstructiveRational.zero_lt_fraction_one⟩⟩
private local instance : IsOrderedRing C := FiniteMeasurablePartition.cutOrderedRing

universe u
variable {X : Type u} {Ω : Type*}

/-- The pointwise midpoint inequality passes to the actual finite sample
average, with no empirical measure construction needed. -/
theorem radial_sample_average_pair_bound
    (d : DistanceData C X) (φ : C → C) (hc : HasNonnegativeCutChordConvexity φ)
    (hm : ∀ s t, 0 ≤ s → s ≤ t → φ s ≤ φ t)
    (sample : ℕ → X) {n : ℕ} (hn : 0 < n) (x anchor : X) :
    φ (cutPopulationHalf (d.dist x anchor))+φ (cutPopulationHalf (d.dist x anchor)) ≤
      cutAverage (fun i => φ (d.dist x (sample i))) n+
      cutAverage (fun i => φ (d.dist anchor (sample i))) n := by
  have H := cutAverage_mono (fun i => cutLoss_midpoint_triangle_bound hc hm
    (d.nonnegative x anchor) (d.nonnegative x (sample i)) (d.nonnegative anchor (sample i))
    ((d.triangle x (sample i) anchor).trans_eq (by rw [d.symmetric (sample i) anchor]))) n
  rw [cutAverage_const_of_pos _ hn,finiteLaw_average_add] at H
  exact H

/-- An upper bound at the anchor and a unit approximate-minimum error
bound the loss of half the anchor distance. This controls all approximate
minimizers, including when their set contains many points. -/
theorem radial_sample_approximate_half_loss_le
    (d : DistanceData C X) (φ : C → C) (hc : HasNonnegativeCutChordConvexity φ)
    (hm : ∀ s t, 0 ≤ s → s ≤ t → φ s ≤ φ t)
    (sample : ℕ → X) {n : ℕ} (hn : 0 < n) (anchor x : X) {B err : C}
    (hAnchor : cutAverage (fun i => φ (d.dist anchor (sample i))) n ≤ B)
    (hErr : err ≤ 1)
    (hx : IsCutApproximateMinOn
      (fun z => cutAverage (fun i => φ (d.dist z (sample i))) n) univ x err) :
    φ (cutPopulationHalf (d.dist x anchor)) ≤ B+1 := by
  have H := radial_sample_average_pair_bound d φ hc hm sample hn x anchor
  have hTwo : HasPositiveLowerBound (1+1 : C) := by
    have Hpos := ofBase_hasPositiveLowerBound (by decide : (0 : Q) < 1+1)
    rwa [ofBase_add] at Hpos
  apply le_of_cut_mul_le_mul_right hTwo
  have H' := H.trans (BracketedReal.add_le_add
    ((hx.2 anchor trivial).trans (BracketedReal.add_le_add hAnchor hErr)) hAnchor)
  have H'' := H'.trans (BracketedReal.add_le_add le_rfl
    (le_add_of_nonneg_right finiteLaw_one_positive.nonneg))
  simpa only [mul_add,mul_one] using H''

/-- Strict increase on the nonnegative ray turns a half-distance loss
bound into a distance bound at a supplied inverse value. -/
theorem radial_distance_le_inverse_of_half_loss_le
    (d : DistanceData C X) (φ : C → C)
    (hStrict : ∀ a b, 0 ≤ a → HasPositiveLowerBound (b-a) →
      HasPositiveLowerBound (φ b-φ a))
    (anchor x : X) {r I : C} (hr : 0 ≤ r) (hInverse : φ r = I)
    (hLoss : φ (cutPopulationHalf (d.dist x anchor)) ≤ I) :
    d.dist anchor x ≤ r+r := by
  have hHalf : cutPopulationHalf (d.dist x anchor) ≤ r := by
    apply sub_nonpos.mp
    apply cut_le_zero_of_not_hasPositiveLowerBound
    intro hp
    have hp' := hStrict r (cutPopulationHalf (d.dist x anchor)) hr hp
    rw [hInverse] at hp'
    obtain ⟨e,he,hLower⟩ := hp'
    exact (not_le_of_gt he) (ofBase_le_iff.mp
      ((ofBase_le_of_lower hLower).trans (sub_nonpos.mpr hLoss)))
  rw [d.symmetric anchor x]
  exact (cutPopulationHalf_add_self (d.dist x anchor)).symm.trans_le
    (BracketedReal.add_le_add hHalf hHalf)

variable [MeasurableSpace X] [MeasurableSpace Ω]

/-- PHI1 `Cons`: every global approximate empirical minimizer approaches
the entire actual population mean set almost surely. All analytic and
probabilistic hypotheses are the actual article hypotheses with a supplied
complete sample law and explicit propositional excluded middle. -/
theorem radial_global_approximateMin_consistency
    (em : ∀ P : Prop, P ∨ ¬ P) {μ : CutMeasure X} (ν : CutMeasure Ω)
    (hComplete : IsCompleteCutMeasure ν) (hprob : μ.total = 1)
    (d : DistanceData C X) (hBorel : BorelCompatible d) (hProper : ProperMetric d)
    (φ : C → C) (hφ : FiniteGrowthLoss φ) (hSome : FiniteSomewhere μ d φ)
    (T : ℕ → Ω → X) (hT : ∀ k, Measurable (T k))
    (hMap : ∀ k, ν.map (T k) (hT k) = μ)
    (hind : ∀ i j, i ≠ j → CutEventIndependent ν (hT i) (hT j))
    {err : ℕ → C}
    (he : ∀ η : Q, 0 < η → ∃ N : ℕ, ∀ n ≥ N, err n ≤ q η) :
    ∃ E : Set Ω, ∃ hE : MeasurableSet E, ν.value E hE = 0 ∧ ∀ ω ∉ E,
      ∀ ε : Q, 0 < ε → ∃ N : ℕ, ∀ n ≥ N, ∀ x : X,
        IsCutApproximateMinOn
          (fun z => cutAverage (fun i => φ (d.dist z (T i ω))) n) univ x (err n) →
          ∃ z ∈ meanSet μ d φ, d.dist x z ≤ q ε := by
  obtain ⟨anchor,hAnchorFin⟩ := hSome
  obtain ⟨γ,hγ,hStep⟩ := hφ.growth
  let hm := hφ.admissible.monotone em
  let hFin := radial_finiteValue_everywhere_of_growth μ d φ hφ.admissible.nonnegative
    hm hγ hStep anchor hAnchorFin
  let F := finiteRadialObjective em μ d φ hφ.admissible.nonnegative hFin
  let I := F anchor+1+1
  have hI : 0 ≤ I := BracketedReal.add_nonneg (BracketedReal.add_nonneg
    (finiteRadialObjective_nonnegative em μ d φ hφ.admissible.nonnegative hFin anchor)
    finiteLaw_one_positive.nonneg) finiteLaw_one_positive.nonneg
  let r := cutLossInverse em φ hφ.admissible.convex hφ.admissible.zero hm
    hφ.admissible.positiveAtOne I hI
  have hInv := cutLossInverse_spec em φ hφ.admissible.convex hφ.admissible.zero
    hφ.admissible.nonnegative hm hφ.admissible.positiveAtOne I hI
  obtain ⟨B,hBpos,hB⟩ := UniformSimpleApproximation.exists_pos_ofBase_ge (r+r)
  obtain ⟨m,hmB⟩ := Archimedean.arch B ConstructiveRational.zero_lt_fraction_one
  change B ≤ m • (1 : Q) at hmB
  have hBm : B ≤ ((m+1 : ℕ) : Q) := by
    rw [Nat.cast_add,Nat.cast_one]
    exact (show B ≤ (m : Q) from by simpa only [nsmul_one] using hmB).trans
      (le_add_of_nonneg_right ConstructiveRational.zero_lt_fraction_one.le)
  let K := cutIntegerClosedBall d anchor m
  have hTrapLoss (x : X) (hx : φ (cutPopulationHalf (d.dist x anchor)) ≤ I) : x ∈ K :=
    (radial_distance_le_inverse_of_half_loss_le d φ hφ.admissible.strictlyIncreasing
      anchor x hInv.1 hInv.2 hx).trans (hB.trans (ofBase_le_iff.mpr hBm))
  have hSublevel (x : X) (hx : F x ≤ F anchor) : x ∈ K := by
    apply hTrapLoss
    exact (finiteRadialObjective_sublevel_half_loss_le em μ hprob d hBorel φ
      hφ.admissible.convex hφ.admissible.nonnegative hm hFin anchor x hx).trans
      ((le_add_of_nonneg_right finiteLaw_one_positive.nonneg).trans
        (le_add_of_nonneg_right finiteLaw_one_positive.nonneg))
  have hAnchorK : anchor ∈ K := hSublevel anchor le_rfl
  have hMod : CutUniformScalarModulus d K F :=
    finiteRadialObjective_uniformScalarModulus_integerBall em μ d φ
      hφ.admissible.convex hφ.admissible.nonnegative hm hγ hStep hFin anchor m
  obtain ⟨E,hE,hNull,hUniform⟩ := radial_uniform_cutAverage_on_compact em ν hComplete hprob
    d hBorel K (hProper anchor m) φ hφ.admissible.convex hφ.admissible.nonnegative
    hm hγ hStep anchor hAnchorFin T hT hMap hind
  refine ⟨E,hE,hNull,fun ω hω => ?_⟩
  have hu : CutUniformConvergenceOn K
      (fun n z => cutAverage (fun i => φ (d.dist z (T i ω))) n) F := hUniform ω hω
  have hEmpTrap : ∃ N : ℕ, ∀ n ≥ N, ∀ x : X,
      IsCutApproximateMinOn
        (fun z => cutAverage (fun i => φ (d.dist z (T i ω))) n) univ x (err n) → x ∈ K := by
    obtain ⟨A,hA⟩ := hu 1 ConstructiveRational.zero_lt_fraction_one
    obtain ⟨D,hD⟩ := he 1 ConstructiveRational.zero_lt_fraction_one
    refine ⟨max 1 (max A D),fun n hn x hx => ?_⟩
    have hnPos : 0 < n := (Nat.zero_lt_succ 0).trans_le ((le_max_left _ _).trans hn)
    have hnA : A ≤ n := (le_max_left _ _).trans ((le_max_right _ _).trans hn)
    have hnD : D ≤ n := (le_max_right _ _).trans ((le_max_right _ _).trans hn)
    have hAnchorAvg : cutAverage (fun i => φ (d.dist anchor (T i ω))) n ≤ F anchor+1 :=
      ((cutDistanceData_dist_le_iff finiteLaw_one_positive.nonneg).mp
        (hA n hnA anchor hAnchorK)).1
    apply hTrapLoss
    exact radial_sample_approximate_half_loss_le d φ hφ.admissible.convex hm
      (fun i => T i ω) hnPos anchor x hAnchorAvg (hD n hnD) hx
  have hCons := cutGlobalApproximateMin_eventually_near_argmin_of_compact_of_em
    d (hProper anchor m) hMod em anchor hAnchorK hSublevel hu he hEmpTrap
  have hMean : meanSet μ d φ = cutArgminSet F univ :=
    radialMinimizers_eq_finiteArgmin em μ d φ hφ.admissible.nonnegative hFin
  simpa only [hMean] using hCons

/-- The exact empirical argmin version follows with zero tolerance.
It quantifies over the whole argmin set rather than a selected sequence. -/
theorem radial_global_min_consistency
    (em : ∀ P : Prop, P ∨ ¬ P) {μ : CutMeasure X} (ν : CutMeasure Ω)
    (hComplete : IsCompleteCutMeasure ν) (hprob : μ.total = 1)
    (d : DistanceData C X) (hBorel : BorelCompatible d) (hProper : ProperMetric d)
    (φ : C → C) (hφ : FiniteGrowthLoss φ) (hSome : FiniteSomewhere μ d φ)
    (T : ℕ → Ω → X) (hT : ∀ k, Measurable (T k))
    (hMap : ∀ k, ν.map (T k) (hT k) = μ)
    (hind : ∀ i j, i ≠ j → CutEventIndependent ν (hT i) (hT j)) :
    ∃ E : Set Ω, ∃ hE : MeasurableSet E, ν.value E hE = 0 ∧ ∀ ω ∉ E,
      ∀ ε : Q, 0 < ε → ∃ N : ℕ, ∀ n ≥ N, ∀ x : X,
        IsCutMinOn (fun z => cutAverage (fun i => φ (d.dist z (T i ω))) n) univ x →
          ∃ z ∈ meanSet μ d φ, d.dist x z ≤ q ε := by
  obtain ⟨E,hE,hNull,hCons⟩ := radial_global_approximateMin_consistency
    em ν hComplete hprob d hBorel hProper φ hφ hSome T hT hMap hind
    (err := fun _ => 0) (fun η hη => ⟨0,fun _ _ => ofBase_le_iff.mpr hη.le⟩)
  refine ⟨E,hE,hNull,fun ω hω ε hε => ?_⟩
  obtain ⟨N,hN⟩ := hCons ω hω ε hε
  refine ⟨N,fun n hn x hx => hN n hn x ⟨hx.1,fun y hy => ?_⟩⟩
  simpa only [_root_.add_zero] using hx.2 y hy

end PHI1Paper.FiniteValueLaw
