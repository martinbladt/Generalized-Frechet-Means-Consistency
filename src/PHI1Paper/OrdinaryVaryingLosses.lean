module

public import PHI1Paper.CenteredVaryingLosses
public import PHI1Paper.UniformConsistency

@[expose] public section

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
private local instance (priority := 2000) : AddLeftReflectLE Q where
  le_of_add_le_add_left h := IsOrderedCancelAddMonoid.le_of_add_le_add_left _ _ _ h
private local instance (priority := 2000) : AddRightReflectLE Q where
  le_of_add_le_add_right h := IsOrderedCancelAddMonoid.le_of_add_le_add_right _ _ _ h
private local instance : IsOrderedRing C := FiniteMeasurablePartition.cutOrderedRing

variable {X : Type u} [MeasurableSpace X]

/-- The centered population argmin is exactly the original mean set
whenever the ordinary radial values are finite. -/
theorem centeredArgmin_eq_meanSet_of_finite
    (em : ∀ P : Prop, P ∨ ¬ P) (μ : CutMeasure X) (d : DistanceData C X)
    (hBorel : BorelCompatible d) (Ψ : Set (C → C)) (hne : Ψ.Nonempty)
    (hΨ : ∀ φ ∈ Ψ, AdmissibleLoss φ) (hCompact : HasLossOpenSubcovers.{u} Ψ) (z : X)
    (hMoment : HasCenteredMoment em μ d Ψ hne hΨ hCompact z) (φ : Ψ)
    (hFin : ∀ x, FiniteAt μ d φ.val x) :
    cutArgminSet (centeredObjective em μ d Ψ hne hΨ hCompact z hMoment φ) univ = meanSet μ d φ.val := by
  rw [centeredObjective_finite_argmin_eq em μ d hBorel Ψ hne hΨ hCompact z hMoment φ hFin univ]
  exact (radialMinimizers_eq_finiteArgmin em μ d φ.val (hΨ φ.val φ.property).nonnegative hFin).symm

/-- Uniform continuity of the complete minimizing graph under precisely
the ordinary uniform-consistency envelope hypotheses. -/
theorem ordinary_mean_uniform_continuity (em : ∀ P : Prop, P ∨ ¬ P)
    (μ : CutMeasure X) (hProb : μ.total = 1) (d : DistanceData C X)
    (hBorel : BorelCompatible d) (hProper : ProperMetric d)
    (Ψ : Set (C → C)) (hne : Ψ.Nonempty) (ψ : C → C) (hψ : FiniteGrowthLoss ψ)
    (hΨ : ∀ φ ∈ Ψ, FiniteGrowthLoss φ)
    (hDom : ∀ φ ∈ Ψ, ∀ t, 0 ≤ t → φ t ≤ ψ t)
    (hSome : FiniteSomewhere μ d ψ) (hCompact : HasLossOpenSubcovers.{u} Ψ)
    (hUnique : ∀ φ : Ψ, ∀ x ∈ meanSet μ d φ.val, ∀ y ∈ meanSet μ d φ.val, x = y) :
    ∀ ε : Q, 0 < ε → ∃ B : C, 0 ≤ B ∧ ∃ r : Q, 0 < r ∧
      ∀ φ θ : Ψ, LossWindowClose φ.val θ.val B r →
        ∀ m ∈ meanSet μ d φ.val, ∀ t ∈ meanSet μ d θ.val, d.dist m t ≤ q ε := by
  obtain ⟨z,hz⟩ := hSome
  have hSome : FiniteSomewhere μ d ψ := ⟨z,hz⟩
  let hAd := fun φ hφ => (hΨ φ hφ).admissible
  let hMoment := dominated_envelope_hasCenteredMoment em μ d Ψ hne hAd hCompact ψ hψ hDom hSome z
  let F := centeredObjective em μ d Ψ hne hAd hCompact z hMoment
  have hEq (φ : Ψ) : cutArgminSet (F φ) univ = meanSet μ d φ.val :=
    centeredArgmin_eq_meanSet_of_finite em μ d hBorel Ψ hne hAd hCompact z hMoment φ
      (family_finiteAt em μ d Ψ ψ hψ hSome hDom φ)
  have hUniqueC : ∀ φ : Ψ, ∀ x ∈ cutArgminSet (F φ) univ,
      ∀ y ∈ cutArgminSet (F φ) univ, x = y := by
    intro φ x hx y hy
    rw [hEq φ] at hx hy
    exact hUnique φ x hx y hy
  intro ε hε
  obtain ⟨B,hB,r,hr,hMod⟩ := centered_mean_uniform_continuity em μ hProb d hBorel hProper
    Ψ hne hAd hCompact z hMoment hUniqueC ε hε
  refine ⟨B,hB,r,hr,fun φ θ hClose m hm t ht => ?_⟩
  apply hMod φ θ hClose m ?_ t ?_
  · rwa [hEq φ]
  · rwa [hEq θ]

/-- Any supplied ordinary population minimizer map is continuous for the
actual compact-open loss topology. Existence is kept relational. -/
theorem ordinary_meanSelector_continuous (em : ∀ P : Prop, P ∨ ¬ P)
    (μ : CutMeasure X) (hProb : μ.total = 1) (d : DistanceData C X)
    (hBorel : BorelCompatible d) (hProper : ProperMetric d)
    (Ψ : Set (C → C)) (hne : Ψ.Nonempty) (ψ : C → C) (hψ : FiniteGrowthLoss ψ)
    (hΨ : ∀ φ ∈ Ψ, FiniteGrowthLoss φ)
    (hDom : ∀ φ ∈ Ψ, ∀ t, 0 ≤ t → φ t ≤ ψ t)
    (hSome : FiniteSomewhere μ d ψ) (hCompact : HasLossOpenSubcovers.{u} Ψ)
    (hUnique : ∀ φ : Ψ, ∀ x ∈ meanSet μ d φ.val, ∀ y ∈ meanSet μ d φ.val, x = y)
    (m : Ψ → X) (hm : ∀ φ, m φ ∈ meanSet μ d φ.val) :
    @Continuous Ψ X (lossWindowTopology Ψ) (cutDistanceTopology d) m := by
  letI : TopologicalSpace Ψ := lossWindowTopology Ψ
  letI : TopologicalSpace X := cutDistanceTopology d
  refine ⟨?_⟩
  intro U hU φ hφ
  obtain ⟨ε,hε,hBall⟩ := hU (m φ) hφ
  obtain ⟨B,hB,r,hr,hMod⟩ := ordinary_mean_uniform_continuity em μ hProb d hBorel hProper
    Ψ hne ψ hψ hΨ hDom hSome hCompact hUnique ε hε
  exact ⟨B,hB,r,hr,fun θ hθ => hBall (m θ)
    ((d.symmetric _ _).trans_le (hMod θ φ hθ (m θ) (hm θ) (m φ) (hm φ)))⟩

variable {Ω : Type v} [MeasurableSpace Ω]

/-- Literal Hausdorff convergence for data-dependent losses in the
ordinary envelope setting. The target is the original population mean
set of the limiting loss; the loss and empirical objective may use the
same observations. -/
theorem ordinary_dataDependent_Hausdorff (em : ∀ P : Prop, P ∨ ¬ P)
    (μ : CutMeasure X) (ν : CutMeasure Ω) (hProb : μ.total = 1)
    (hComplete : MeasureUniqueness.IsCompleteCutMeasure ν)
    (d : DistanceData C X) (hBorel : BorelCompatible d) (hProper : ProperMetric d)
    (Ψ : Set (C → C)) (hne : Ψ.Nonempty) (ψ : C → C) (hψ : FiniteGrowthLoss ψ)
    (hΨ : ∀ φ ∈ Ψ, FiniteGrowthLoss φ)
    (hDom : ∀ φ ∈ Ψ, ∀ t, 0 ≤ t → φ t ≤ ψ t)
    (hSome : FiniteSomewhere μ d ψ) (hCompact : HasLossOpenSubcovers.{u} Ψ)
    (hUnique : ∀ φ : Ψ, ∀ x ∈ meanSet μ d φ.val, ∀ y ∈ meanSet μ d φ.val, x = y)
    (T : ℕ → Ω → X) (hT : ∀ i, Measurable (T i))
    (hMap : ∀ i, ν.map (T i) (hT i) = μ)
    (hind : ∀ i j, i ≠ j → CutEventIndependent ν (hT i) (hT j))
    (φn : Ω → ℕ → Ψ) (φlim : Ω → Ψ)
    (hLoss : ∃ L : Set Ω, ∃ hL : MeasurableSet L, ν.value L hL = 0 ∧
      ∀ ω ∉ L, LossWindowConverges (fun n => (φn ω n).val) (φlim ω).val) :
    let A (ω : Ω) (n : ℕ) := cutArgminSet (cutEmpiricalRadialCost d (φn ω (n+1)).val (fun i => T i ω) (n+1)) univ
    let P (ω : Ω) := meanSet μ d (φlim ω).val
    let hA (ω : Ω) (n : ℕ) := empirical_argmin_nonempty_compact_of_admissible em d hProper (φn ω (n+1)).val
      (hΨ _ (φn ω (n+1)).property).admissible (fun i => T i ω) (Nat.succ_pos n)
    let hP (ω : Ω) := (familyMean_nonempty_compact em μ hProb d hBorel hProper Ψ ψ hψ hΨ hDom hSome (φlim ω)).1
    ∃ E : Set Ω, ∃ hE : MeasurableSet E, ν.value E hE = 0 ∧
      ∀ ω ∉ E, CutConvergesTo (fun n => oneSidedHausdorff em d (A ω n) (P ω) (hA ω n).1 (hA ω n).2 (hP ω)) 0 := by
  obtain ⟨z,hz⟩ := hSome
  have hSome : FiniteSomewhere μ d ψ := ⟨z,hz⟩
  let hAd := fun φ hφ => (hΨ φ hφ).admissible
  let hMoment := dominated_envelope_hasCenteredMoment em μ d Ψ hne hAd hCompact ψ hψ hDom hSome z
  let F := centeredObjective em μ d Ψ hne hAd hCompact z hMoment
  have hEq (φ : Ψ) : cutArgminSet (F φ) univ = meanSet μ d φ.val :=
    centeredArgmin_eq_meanSet_of_finite em μ d hBorel Ψ hne hAd hCompact z hMoment φ
      (family_finiteAt em μ d Ψ ψ hψ hSome hDom φ)
  have hUniqueC : ∀ φ : Ψ, ∀ x ∈ cutArgminSet (F φ) univ,
      ∀ y ∈ cutArgminSet (F φ) univ, x = y := by
    intro φ x hx y hy
    rw [hEq φ] at hx hy
    exact hUnique φ x hx y hy
  have H := centered_dataDependent_Hausdorff em μ ν hProb hComplete d hBorel hProper
    Ψ hne hAd hCompact z hMoment hUniqueC T hT hMap hind φn φlim hLoss
  dsimp only [F] at hEq
  dsimp only at H ⊢
  simpa only [hEq] using H

end PhiMeans.ChoiceFree.PHI1
