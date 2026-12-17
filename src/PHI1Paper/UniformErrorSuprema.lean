module

public import PHI1Paper.ExtendedBounds
public import PHI1Paper.CenteredConsistency
public import PHI1Paper.FixedConsistency

@[expose] public section

/-! # Actual all-index error suprema for the PHI1 uniform laws

The nonnegative extended supremum has a zero seed, so empty compact sets
and empty loss families require no special nonemptiness hypothesis.
Each statistical wrapper preserves precisely the existing null event and
inputs. Supremum-error convergence is now about an actual extended scalar
sequence, including potentially unbounded early indices.
-/
namespace PhiMeans.ChoiceFree.PHI1

open Set BracketedReal ExtendedCutIntegral PHI1ACFree.CompactAnalysis
set_option autoImplicit false
universe u v w
local notation "C" => CutReal
local notation "Q" => ConstructiveRational
local notation "q" => (ofBase : Q → C)
private local instance (priority := 2000) : IsOrderedRing Q :=
  BracketedReal.orderedRingOfStrictLinearOrder
private local instance (priority := 2000) : NoMaxOrder Q :=
  ⟨fun a => ⟨a + 1, lt_add_of_pos_right a ConstructiveRational.zero_lt_fraction_one⟩⟩
private local instance (priority := 2000) : AddLeftReflectLE Q where
  le_of_add_le_add_left h := IsOrderedCancelAddMonoid.le_of_add_le_add_left _ _ _ h
private local instance (priority := 2000) : AddRightReflectLE Q where
  le_of_add_le_add_right h := IsOrderedCancelAddMonoid.le_of_add_le_add_right _ _ _ h
private local instance : IsOrderedRing C := FiniteMeasurablePartition.cutOrderedRing

variable {I : Type w}

/-- Actual nonnegative extended error supremum, defined at every index. -/
def uniformErrorSup (active : Set I) (G : ℕ → I → C) (F : I → C) (n : ℕ) : Set Q :=
  extendedSupremum {a | a = 0 ∨ ∃ i ∈ active, a = cutDistanceData.dist (G n i) (F i)}

theorem uniformErrorSup_upper_iff (active : Set I) (G : ℕ → I → C)
    (F : I → C) (n : ℕ) (b : C) :
    uniformErrorSup active G F n ⊆ finiteLowerCut b ↔
      0 ≤ b ∧ ∀ i ∈ active, cutDistanceData.dist (G n i) (F i) ≤ b := by
  unfold uniformErrorSup
  rw [extendedSupremum_subset_finiteLowerCut_iff]
  constructor
  · intro h
    exact ⟨h 0 (Or.inl rfl),fun i hi => h _ (Or.inr ⟨i,hi,rfl⟩)⟩
  · intro h a ha
    rcases ha with rfl | ⟨i,hi,rfl⟩
    · exact h.1
    · exact h.2 i hi

theorem uniformErrorSup_nonnegative (active : Set I) (G : ℕ → I → C)
    (F : I → C) (n : ℕ) : finiteLowerCut 0 ⊆ uniformErrorSup active G F n :=
  fun _ hr => ⟨0,Or.inl rfl,hr⟩

theorem uniformErrorSup_empty (G : ℕ → I → C) (F : I → C) (n : ℕ) :
    uniformErrorSup ∅ G F n = finiteLowerCut 0 := by
  apply Set.Subset.antisymm
  · exact (uniformErrorSup_upper_iff ∅ G F n 0).mpr ⟨le_rfl,fun _ h => h.elim⟩
  · exact uniformErrorSup_nonnegative ∅ G F n

/-- Actual extended-supremum convergence is exactly the original uniform
convergence predicate, even if the active set is empty. Positivity ranges
over all cut-real accuracies; no chosen accuracy sequence is supplied. -/
theorem uniformErrorSup_converges_iff (active : Set I) (G : ℕ → I → C) (F : I → C) :
    CutUniformConvergenceOn active G F ↔
      ∀ η : C, HasPositiveLowerBound η → ∃ N : ℕ, ∀ n ≥ N,
        uniformErrorSup active G F n ⊆ finiteLowerCut η := by
  constructor
  · intro h η hη
    obtain ⟨r,hr,hLower⟩ := hη
    obtain ⟨N,hN⟩ := h r hr
    refine ⟨N,fun n hn => (uniformErrorSup_upper_iff active G F n η).mpr ⟨?_,?_⟩⟩
    · exact (ofBase_le_iff.mpr hr.le).trans (ofBase_le_of_lower hLower)
    · exact fun i hi => (hN n hn i hi).trans (ofBase_le_of_lower hLower)
  · intro h ε hε
    obtain ⟨N,hN⟩ := h (q ε) (ofBase_hasPositiveLowerBound hε)
    exact ⟨N,fun n hn => ((uniformErrorSup_upper_iff active G F n (q ε)).mp (hN n hn)).2⟩

variable {X : Type u} {Ω : Type v} [MeasurableSpace X] [MeasurableSpace Ω]

/-- Fixed-loss compact Glivenko--Cantelli with an actual error-supremum
sequence. The original finite-somewhere hypothesis supplies all integrals. -/
theorem compactGC_errorSup (em : ∀ P : Prop, P ∨ ¬ P)
    (μ : CutMeasure X) (ν : CutMeasure Ω) (hProb : μ.total = 1)
    (hComplete : MeasureUniqueness.IsCompleteCutMeasure ν)
    (d : DistanceData C X) (hBorel : BorelCompatible d)
    (φ : C → C) (hφ : FiniteGrowthLoss φ) (hSome : FiniteSomewhere μ d φ)
    (T : ℕ → Ω → X) (hT : ∀ k, Measurable (T k))
    (hMap : ∀ k, ν.map (T k) (hT k) = μ)
    (hind : ∀ i j, i ≠ j → CutEventIndependent ν (hT i) (hT j))
    {K : Set X} (hCompact : HasFiniteCutOpenSubcovers.{u,u} d K) :
    ∃ hFin : ∀ x, FiniteAt μ d φ x,
    ∃ E : Set Ω, ∃ hE : MeasurableSet E, ν.value E hE = 0 ∧
      ∀ ω ∉ E, ∀ η : C, HasPositiveLowerBound η → ∃ N : ℕ, ∀ n ≥ N,
        uniformErrorSup K (fun n => cutEmpiricalRadialCost d φ (fun i => T i ω) n)
          (finiteObjective em μ d φ hφ.admissible hFin) n ⊆ finiteLowerCut η := by
  obtain ⟨hFin,E,hE,hZero,hLaw⟩ := compactGC em μ ν hProb hComplete d hBorel
    φ hφ hSome T hT hMap hind hCompact
  exact ⟨hFin,E,hE,hZero,fun ω hω => (uniformErrorSup_converges_iff _ _ _).mp (hLaw ω hω)⟩

/-- Joint loss/centre uniform law with its actual all-index extended
error supremum. No compactness or nonemptiness of the loss family is added. -/
theorem compactGCUnif_errorSup (em : ∀ P : Prop, P ∨ ¬ P)
    (μ : CutMeasure X) (ν : CutMeasure Ω) (hProb : μ.total = 1)
    (hComplete : MeasureUniqueness.IsCompleteCutMeasure ν)
    (d : DistanceData C X) (hBorel : BorelCompatible d)
    (Ψ : Set (C → C)) (ψ : C → C) (hψ : FiniteGrowthLoss ψ)
    (hΨ : ∀ φ ∈ Ψ, AdmissibleLoss φ) (hDom : ∀ φ ∈ Ψ, ∀ t, 0 ≤ t → φ t ≤ ψ t)
    (hSome : FiniteSomewhere μ d ψ) {K : Set X} (hCompact : HasFiniteCutOpenSubcovers.{u,u} d K)
    (T : ℕ → Ω → X) (hT : ∀ k, Measurable (T k))
    (hMap : ∀ k, ν.map (T k) (hT k) = μ)
    (hind : ∀ i j, i ≠ j → CutEventIndependent ν (hT i) (hT j)) :
    let hFin := family_finiteAt em μ d Ψ ψ hψ hSome hDom
    ∃ E : Set Ω, ∃ hE : MeasurableSet E, ν.value E hE = 0 ∧
      ∀ ω ∉ E, ∀ η : C, HasPositiveLowerBound η → ∃ N : ℕ, ∀ n ≥ N,
        uniformErrorSup (univ : Set (Ψ × K))
          (fun n p => cutEmpiricalRadialCost d p.1.val (fun i => T i ω) n p.2.val)
          (fun p => finiteObjective em μ d p.1.val (hΨ p.1.val p.1.property) (hFin p.1) p.2.val)
          n ⊆ finiteLowerCut η := by
  obtain ⟨E,hE,hZero,hLaw⟩ := compactGCUnif em μ ν hProb hComplete d hBorel
    Ψ ψ hψ hΨ hDom hSome hCompact T hT hMap hind
  exact ⟨E,hE,hZero,fun ω hω => (uniformErrorSup_converges_iff _ _ _).mp (hLaw ω hω)⟩

/-- The one-centre Glivenko--Cantelli theorem with its actual supremum
over all dominated losses, on exactly the original almost-sure event. -/
theorem glivenko_errorSup (em : ∀ P : Prop, P ∨ ¬ P)
    (μ : CutMeasure X) (ν : CutMeasure Ω) (hProb : μ.total = 1)
    (hComplete : MeasureUniqueness.IsCompleteCutMeasure ν)
    (d : DistanceData C X) (hBorel : BorelCompatible d)
    (Ψ : Set (C → C)) (ψ : C → C) (hψ : FiniteGrowthLoss ψ)
    (hΨ : ∀ φ ∈ Ψ, AdmissibleLoss φ) (hDom : ∀ φ ∈ Ψ, ∀ t, 0 ≤ t → φ t ≤ ψ t)
    (hSome : FiniteSomewhere μ d ψ) (z : X)
    (T : ℕ → Ω → X) (hT : ∀ k, Measurable (T k))
    (hMap : ∀ k, ν.map (T k) (hT k) = μ)
    (hind : ∀ i j, i ≠ j → CutEventIndependent ν (hT i) (hT j)) :
    let hFin := family_finiteAt em μ d Ψ ψ hψ hSome hDom
    ∃ E : Set Ω, ∃ hE : MeasurableSet E, ν.value E hE = 0 ∧
      ∀ ω ∉ E, ∀ η : C, HasPositiveLowerBound η → ∃ N : ℕ, ∀ n ≥ N,
        uniformErrorSup (univ : Set Ψ)
          (fun n φ => cutEmpiricalRadialCost d φ.val (fun i => T i ω) n z)
          (fun φ => finiteObjective em μ d φ.val (hΨ φ.val φ.property) (hFin φ) z)
          n ⊆ finiteLowerCut η := by
  obtain ⟨E,hE,hZero,hLaw⟩ := glivenko em μ ν hProb hComplete d hBorel
    Ψ ψ hψ hΨ hDom hSome z T hT hMap hind
  exact ⟨E,hE,hZero,fun ω hω => (uniformErrorSup_converges_iff _ _ _).mp (hLaw ω hω)⟩

/-- The centred compact-uniform law with its actual joint error supremum.
No ordinary-loss moment or finite-growth premise is introduced. -/
theorem centered_compactLaw_errorSup (em : ∀ P : Prop, P ∨ ¬ P)
    (μ : CutMeasure X) (ν : CutMeasure Ω) (hProb : μ.total = 1)
    (hComplete : MeasureUniqueness.IsCompleteCutMeasure ν)
    (d : DistanceData C X) (hBorel : BorelCompatible d)
    (Ψ : Set (C → C)) (hne : Ψ.Nonempty)
    (hΨ : ∀ φ ∈ Ψ, AdmissibleLoss φ) (hCompact : HasLossOpenSubcovers.{u} Ψ) (z : X)
    (hMoment : HasCenteredMoment em μ d Ψ hne hΨ hCompact z)
    (R : C) (hR : HasPositiveLowerBound R) {K : Set X}
    (hK : ∀ x ∈ K, d.dist z x ≤ R) (hKC : HasFiniteCutOpenSubcovers.{u,u} d K)
    (T : ℕ → Ω → X) (hT : ∀ i, Measurable (T i))
    (hMap : ∀ i, ν.map (T i) (hT i) = μ)
    (hind : ∀ i j, i ≠ j → CutEventIndependent ν (hT i) (hT j)) :
    ∃ E : Set Ω, ∃ hE : MeasurableSet E, ν.value E hE = 0 ∧
      ∀ ω ∉ E, ∀ η : C, HasPositiveLowerBound η → ∃ N : ℕ, ∀ n ≥ N,
        uniformErrorSup (univ : Set (Ψ × K))
          (fun n p => cutAverage (fun i => centeredIntegrand d p.1.val z p.2.val (T i ω)) n)
          (fun p => centeredObjective em μ d Ψ hne hΨ hCompact z hMoment p.1 p.2.val)
          n ⊆ finiteLowerCut η := by
  obtain ⟨E,hE,hZero,hLaw⟩ := centered_compactLaw em μ ν hProb hComplete d hBorel
    Ψ hne hΨ hCompact z hMoment R hR hK hKC T hT hMap hind
  exact ⟨E,hE,hZero,fun ω hω => (uniformErrorSup_converges_iff _ _ _).mp (hLaw ω hω)⟩

end PhiMeans.ChoiceFree.PHI1
