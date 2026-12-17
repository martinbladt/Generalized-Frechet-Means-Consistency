module

public import PHI1Paper.PopulationFamilyCompactness
public import PHI1Paper.UniformLocalization

@[expose] public section

/-! Actual uniform loss-family consistency, with all compactness, localization, scalar strong laws and uniform objective convergence derived in the imported focused modules. -/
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
  ⟨fun a => ⟨a + 1, lt_add_of_pos_right a ConstructiveRational.zero_lt_fraction_one⟩⟩
private local instance : IsOrderedRing C := FiniteMeasurablePartition.cutOrderedRing

variable {X : Type u} [MeasurableSpace X]

/-- Attainment for each family member is derived pointwise, not chosen as
an X-valued function of the loss. -/
theorem familyMean_nonempty_compact (em : ∀ P : Prop, P ∨ ¬ P)
    (μ : CutMeasure X) (hProb : μ.total = 1) (d : DistanceData C X)
    (hBorel : BorelCompatible d) (hProper : ProperMetric d)
    (Ψ : Set (C → C)) (ψ : C → C) (hψ : FiniteGrowthLoss ψ)
    (hΨ : ∀ φ ∈ Ψ, FiniteGrowthLoss φ) (hDom : ∀ φ ∈ Ψ, ∀ t, 0 ≤ t → φ t ≤ ψ t)
    (hSome : FiniteSomewhere μ d ψ) (φ : Ψ) :
    (meanSet μ d φ.val).Nonempty ∧ HasFiniteCutOpenSubcovers.{u,u} d (meanSet μ d φ.val) := by
  obtain ⟨z,hz⟩ := hSome
  have hFin := family_finiteAt em μ d Ψ ψ hψ ⟨z,hz⟩ hDom φ
  obtain ⟨hc,_,m,hm,_⟩ := diametro em μ hProb d hBorel hProper φ.val
    (hΨ φ.val φ.property) ⟨z,hFin z⟩
  exact ⟨⟨m,hm⟩,hc⟩

variable {Ω : Type v} [MeasurableSpace Ω]

/-- The uniform consistency statement, in simultaneous relational form.
All actual minimizers of every empirical objective are controlled on one
measurable full event, with a time uniform over the loss family. -/
theorem UnifCons (em : ∀ P : Prop, P ∨ ¬ P)
    (μ : CutMeasure X) (ν : CutMeasure Ω) (hProb : μ.total = 1)
    (hComplete : MeasureUniqueness.IsCompleteCutMeasure ν)
    (d : DistanceData C X) (hBorel : BorelCompatible d) (hProper : ProperMetric d)
    (Ψ : Set (C → C)) (ψ : C → C) (hψ : FiniteGrowthLoss ψ)
    (hΨ : ∀ φ ∈ Ψ, FiniteGrowthLoss φ) (hDom : ∀ φ ∈ Ψ, ∀ t, 0 ≤ t → φ t ≤ ψ t)
    (hSome : FiniteSomewhere μ d ψ) (hΨCompact : HasLossOpenSubcovers.{u} Ψ)
    (hUnique : ∀ φ : Ψ, ∀ x ∈ meanSet μ d φ.val, ∀ y ∈ meanSet μ d φ.val, x = y)
    (T : ℕ → Ω → X) (hT : ∀ k, Measurable (T k))
    (hMap : ∀ k, ν.map (T k) (hT k) = μ)
    (hind : ∀ i j, i ≠ j → CutEventIndependent ν (hT i) (hT j)) :
    ∃ E : Set Ω, ∃ hE : MeasurableSet E, ν.value E hE = 0 ∧
      ∀ ω ∉ E, ∀ ε : Q, 0 < ε → ∃ N : ℕ, ∀ n ≥ N, 0 < n ∧
        ∀ φ : Ψ, ∀ x ∈ cutArgminSet (cutEmpiricalRadialCost d φ.val (fun i => T i ω) n) univ,
          ∀ m ∈ meanSet μ d φ.val, d.dist x m ≤ q ε := by
  let hAd (φ : C → C) (hφ : φ ∈ Ψ) := (hΨ φ hφ).admissible
  let hFin := family_finiteAt em μ d Ψ ψ hψ hSome hDom
  let F (φ : Ψ) := finiteObjective em μ d φ.val (hAd φ.val φ.property) (hFin φ)
  let G (ω : Ω) (n : ℕ) (φ : Ψ) := cutEmpiricalRadialCost d φ.val (fun i => T i ω) n
  have hM (φ : Ψ) := familyMean_nonempty_compact em μ hProb d hBorel hProper Ψ ψ hψ hΨ hDom hSome φ
  have hEq (φ : Ψ) : meanSet μ d φ.val = cutArgminSet (F φ) univ :=
    radialMinimizers_eq_finiteArgmin em μ d φ.val (hAd φ.val φ.property).nonnegative (hFin φ)
  obtain ⟨a,ha,haΨ⟩ := lossCompact_nondegenerate Ψ hAd hΨCompact
  obtain ⟨z,_,_,K,hK,hTrap,_,E,hE,h0E,hEmp⟩ := compactTightUnif em μ ν hProb d hBorel hProper
    Ψ ψ hψ hAd hDom hSome ha haΨ T hT hMap hind
  have hLocalEq (φ : Ψ) : cutArgminSet (F φ) K = meanSet μ d φ.val := by
    apply Set.ext
    intro x
    constructor
    · intro hx
      obtain ⟨m,hm⟩ := (hM φ).1
      have hm' : IsCutMinOn (F φ) univ m := by rw [hEq φ] at hm; exact hm
      rw [hEq φ]
      exact ⟨trivial,fun y hy => (hx.2 m (hTrap φ hm)).trans (hm'.2 y hy)⟩
    · intro hx
      have hx' : IsCutMinOn (F φ) univ x := by rw [hEq φ] at hx; exact hx
      exact ⟨hTrap φ hx,fun y _ => hx'.2 y trivial⟩
  have hUniqueK : ∀ f ∈ Set.range F, UniqueMinOn K f := by
    intro f hf
    obtain ⟨φ,rfl⟩ := hf
    obtain ⟨m,hm⟩ := (hM φ).1
    have hm' : IsCutMinOn (F φ) K m := by
      change m ∈ cutArgminSet (F φ) K
      rw [hLocalEq φ]
      exact hm
    refine ⟨m,hm',fun x hx => hUnique φ x ?_ m hm⟩
    change x ∈ cutArgminSet (F φ) K at hx
    rwa [hLocalEq φ] at hx
  obtain ⟨hImage,hMod⟩ := contt em μ hProb d hBorel Ψ ψ hψ hΨ hDom hSome hΨCompact hK
  obtain ⟨B,hB,h0B,hLaw⟩ := compactGCUnif em μ ν hProb hComplete d hBorel Ψ ψ hψ hAd hDom hSome
    hK T hT hMap hind
  refine ⟨E ∪ B,measurableSet_union hE hB,MeasureUniqueness.value_union_zero_of_em em ν hE hB h0E h0B,
    fun ω hω ε hε => ?_⟩
  have hωE : ω ∉ E := fun h => hω (Or.inl h)
  have hωB : ω ∉ B := fun h => hω (Or.inr h)
  obtain ⟨δ,hδ,hSep⟩ := epi em d hK (Set.range F) hImage hMod hUniqueK hε
  obtain ⟨s,hs,hsδ⟩ := exists_between hδ
  obtain ⟨η,hη,hηs⟩ := UniformSimpleApproximation.exists_rational_half hs
  have hη0 : (0 : C) ≤ q η := ofBase_le_iff.mpr hη.le
  obtain ⟨L,hL⟩ := hEmp ω hωE
  obtain ⟨N,hN⟩ := hLaw ω hωB η hη
  refine ⟨max L N,fun n hn => ⟨(hL n ((le_max_left _ _).trans hn)).1,?_⟩⟩
  intro φ x hx m hm
  have hxK := (hL n ((le_max_left _ _).trans hn)).2.2 φ hx
  have hmK := hTrap φ hm
  have hmMin : m ∈ cutArgminSet (F φ) K := by rw [hLocalEq φ]; exact hm
  have hX := ((cutDistanceData_dist_le_iff hη0).mp
    (hN n ((le_max_right _ _).trans hn) (φ,⟨x,hxK⟩) trivial)).2
  have hY := ((cutDistanceData_dist_le_iff hη0).mp
    (hN n ((le_max_right _ _).trans hn) (φ,⟨m,hmK⟩) trivial)).1
  have hClose : F φ x ≤ F φ m+q s := calc
    _ ≤ G ω n φ x+q η := hX
    _ ≤ G ω n φ m+q η := BracketedReal.add_le_add (hx.2 m trivial) le_rfl
    _ ≤ F φ m+q η+q η := BracketedReal.add_le_add hY le_rfl
    _ = _ := by rw [_root_.add_assoc,← ofBase_add,hηs]
  apply FiniteMeasurablePartition.cut_le_of_not_ge
  intro hFar
  have hGap := hSep (F φ) ⟨φ,rfl⟩ m hmMin x hxK hFar
  have h := BracketedReal.add_le_add (hGap.trans hClose) (le_rfl : -F φ m ≤ -F φ m)
  have h' : q δ ≤ q s := calc
    _ = (F φ m+q δ)+(-F φ m) := by abel
    _ ≤ (F φ m+q s)+(-F φ m) := h
    _ = _ := by abel
  exact (not_le_of_gt hsδ) (ofBase_le_iff.mp h')

end PhiMeans.ChoiceFree.PHI1
