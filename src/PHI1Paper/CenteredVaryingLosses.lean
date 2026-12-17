module

public import PHI1Paper.CenteredHausdorff
public import PHI1Paper.CenteredAnchor

@[expose] public section

/-! # Continuity of means and data-dependent losses

The compact-open topology is expressed by uniform comparison on bounded
nonnegative scalar windows. Population minima remain a relation; any
supplied minimizer map is continuous. The varying loss may use the same
observations as the empirical objective.
-/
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

private theorem one_pos : HasPositiveLowerBound (1 : C) :=
  ofBase_hasPositiveLowerBound ConstructiveRational.zero_lt_fraction_one

private theorem integer_nonnegative (n : ℕ) : (0 : C) ≤ q (n : Q) := by
  apply ofBase_le_iff.mpr
  induction n with
  | zero => exact le_rfl
  | succ n ih =>
    rw [Nat.cast_succ]
    exact _root_.add_nonneg ih ConstructiveRational.zero_lt_fraction_one.le

/-- The native compact-open topology on a loss family: uniform
neighborhoods on bounded intervals in the nonnegative ray. -/
@[instance_reducible] def lossWindowTopology (Ψ : Set (C → C)) : TopologicalSpace Ψ where
  IsOpen U := ∀ φ ∈ U, ∃ B : C, 0 ≤ B ∧ ∃ r : Q, 0 < r ∧
    ∀ θ : Ψ, LossWindowClose θ.val φ.val B r → θ ∈ U
  isOpen_univ := by
    intro φ _
    exact ⟨0,le_rfl,1,ConstructiveRational.zero_lt_fraction_one,fun _ _ => trivial⟩
  isOpen_inter := by
    intro U V hU hV φ hφ
    obtain ⟨B,hB,r,hr,hBU⟩ := hU φ hφ.1
    obtain ⟨D,hD,s,hs,hDV⟩ := hV φ hφ.2
    refine ⟨B+D,_root_.add_nonneg hB hD,min r s,lt_min hr hs,fun θ hθ => ⟨?_,?_⟩⟩
    · apply hBU θ
      intro t ht htB
      exact (hθ t ht (htB.trans (le_add_of_nonneg_right hD))).trans
        (ofBase_le_iff.mpr (min_le_left r s))
    · apply hDV θ
      intro t ht htD
      exact (hθ t ht (htD.trans (le_add_of_nonneg_left hB))).trans
        (ofBase_le_iff.mpr (min_le_right r s))
  isOpen_sUnion := by
    intro U hU φ hφ
    obtain ⟨V,hV,hφV⟩ := mem_sUnion.mp hφ
    obtain ⟨B,hB,r,hr,hBall⟩ := hU V hV φ hφV
    exact ⟨B,hB,r,hr,fun θ hθ => mem_sUnion.mpr ⟨V,hV,hBall θ hθ⟩⟩

/-- Sequential compact-open convergence written directly in its window
form, without a selected sequence of approximation witnesses. -/
def LossWindowConverges (φn : ℕ → C → C) (φ : C → C) : Prop :=
  ∀ B : C, 0 ≤ B → ∀ r : Q, 0 < r → ∃ N : ℕ, ∀ n ≥ N, LossWindowClose (φn n) φ B r

variable {X : Type u} [MeasurableSpace X]

/-- Actual topological continuity of each centred criterion. -/
theorem centeredObjective_continuous (em : ∀ P : Prop, P ∨ ¬ P)
    (μ : CutMeasure X) (hProb : μ.total = 1) (d : DistanceData C X)
    (hBorel : BorelCompatible d) (Ψ : Set (C → C)) (hne : Ψ.Nonempty)
    (hΨ : ∀ φ ∈ Ψ, AdmissibleLoss φ) (hCompact : HasLossOpenSubcovers.{u} Ψ) (z : X)
    (hMoment : HasCenteredMoment em μ d Ψ hne hΨ hCompact z) (φ : Ψ) :
    @Continuous X C (cutDistanceTopology d) (cutDistanceTopology cutDistanceData)
      (centeredObjective em μ d Ψ hne hΨ hCompact z hMoment φ) := by
  letI : TopologicalSpace X := cutDistanceTopology d
  letI : TopologicalSpace C := cutDistanceTopology cutDistanceData
  let F := centeredObjective em μ d Ψ hne hΨ hCompact z hMoment φ
  refine ⟨?_⟩
  intro U hU x hx
  obtain ⟨ε,hε,hBall⟩ := hU (F x) hx
  let R := d.dist z x+1
  have hR : HasPositiveLowerBound R := one_pos.mono (le_add_of_nonneg_left (d.nonnegative z x))
  obtain ⟨B,hB,r,hr,hMod⟩ := centered_population_jointModulus em μ hProb d hBorel Ψ hne hΨ hCompact z hMoment R hR hε
  refine ⟨min r 1,lt_min hr ConstructiveRational.zero_lt_fraction_one,fun y hxy => hBall (F y) ?_⟩
  have hSelf : LossWindowClose φ.val φ.val B r := fun t _ _ => by
    rw [(cutDistanceData.eq_zero_iff _ _).mpr rfl]
    exact ofBase_le_iff.mpr hr.le
  apply hMod φ φ hSelf x y (le_add_of_nonneg_right one_pos.nonneg) ?_
    (hxy.trans (ofBase_le_iff.mpr (min_le_left r 1)))
  exact (d.triangle z x y).trans
    (BracketedReal.add_le_add le_rfl (hxy.trans (ofBase_le_iff.mpr (min_le_right r 1))))

/-- Uniform continuity of the entire minimizing graph over a compact
loss family with unique population minimizers. -/
theorem centered_mean_uniform_continuity (em : ∀ P : Prop, P ∨ ¬ P)
    (μ : CutMeasure X) (hProb : μ.total = 1) (d : DistanceData C X)
    (hBorel : BorelCompatible d) (hProper : ProperMetric d)
    (Ψ : Set (C → C)) (hne : Ψ.Nonempty)
    (hΨ : ∀ φ ∈ Ψ, AdmissibleLoss φ) (hCompact : HasLossOpenSubcovers.{u} Ψ) (z : X)
    (hMoment : HasCenteredMoment em μ d Ψ hne hΨ hCompact z)
    (hUnique : ∀ φ : Ψ, ∀ x ∈ cutArgminSet (centeredObjective em μ d Ψ hne hΨ hCompact z hMoment φ) univ,
      ∀ y ∈ cutArgminSet (centeredObjective em μ d Ψ hne hΨ hCompact z hMoment φ) univ, x = y) :
    let F := centeredObjective em μ d Ψ hne hΨ hCompact z hMoment
    ∀ ε : Q, 0 < ε → ∃ B : C, 0 ≤ B ∧ ∃ r : Q, 0 < r ∧
      ∀ φ θ : Ψ, LossWindowClose φ.val θ.val B r →
        ∀ m ∈ cutArgminSet (F φ) univ, ∀ t ∈ cutArgminSet (F θ) univ, d.dist m t ≤ q ε := by
  let F := centeredObjective em μ d Ψ hne hΨ hCompact z hMoment
  have hM (φ : Ψ) := centered_populationMin_nonempty_compact em μ hProb d hBorel hProper Ψ hne hΨ hCompact z hMoment φ
  have hz (φ : Ψ) : F φ z = 0 := centeredObjective_anchor_zero em μ d Ψ hne hΨ hCompact z hMoment φ
  obtain ⟨R,hPop⟩ := centered_populationSublevels_bounded em μ hProb d hBorel Ψ hne hΨ hCompact z hMoment 0
  let K := cutIntegerClosedBall d z R
  have hKC : HasFiniteCutOpenSubcovers.{u,u} d K := hProper z R
  have hTrap (φ : Ψ) : cutArgminSet (F φ) univ ⊆ K := fun x hx => hPop φ x ((hx.2 z trivial).trans_eq (hz φ))
  have hLocalEq (φ : Ψ) : cutArgminSet (F φ) K = cutArgminSet (F φ) univ := by
    apply Set.ext
    intro x
    constructor
    · intro hx
      obtain ⟨m,hm⟩ := (hM φ).1
      exact ⟨trivial,fun y hy => (hx.2 m (hTrap φ hm)).trans (hm.2 y hy)⟩
    · intro hx
      exact ⟨hTrap φ hx,fun y _ => hx.2 y trivial⟩
  have hUniqueK : ∀ f ∈ Set.range F, UniqueMinOn K f := by
    intro f hf
    obtain ⟨φ,rfl⟩ := hf
    obtain ⟨m,hm⟩ := (hM φ).1
    have hm' : IsCutMinOn (F φ) K m := by
      change m ∈ cutArgminSet (F φ) K
      rwa [hLocalEq φ]
    refine ⟨m,hm',fun x hx => hUnique φ x ?_ m hm⟩
    change x ∈ cutArgminSet (F φ) K at hx
    rwa [hLocalEq φ] at hx
  let S := q ((R+1 : ℕ) : Q)+1
  have hS : HasPositiveLowerBound S := one_pos.mono (le_add_of_nonneg_left (integer_nonnegative (R+1)))
  have hKS : ∀ x ∈ K, d.dist z x ≤ S := fun x hx => hx.trans (le_add_of_nonneg_right one_pos.nonneg)
  obtain ⟨hImage,hMod⟩ := centered_contt em μ hProb d hBorel Ψ hne hΨ hCompact z hMoment S hS hKS
  change ∀ ε : Q, 0 < ε → ∃ B : C, 0 ≤ B ∧ ∃ r : Q, 0 < r ∧
    ∀ φ θ : Ψ, LossWindowClose φ.val θ.val B r →
      ∀ m ∈ cutArgminSet (F φ) univ, ∀ t ∈ cutArgminSet (F θ) univ, d.dist m t ≤ q ε
  intro ε hε
  obtain ⟨δ,hδ,hSep⟩ := epi em d hKC (Set.range F) hImage hMod hUniqueK hε
  obtain ⟨s,hs,hsδ⟩ := exists_between hδ
  obtain ⟨η,hη,hηs⟩ := UniformSimpleApproximation.exists_rational_half hs
  obtain ⟨B,hB,r,hr,hW⟩ := centered_population_jointModulus em μ hProb d hBorel Ψ hne hΨ hCompact z hMoment S hS hη
  refine ⟨B,hB,r,hr,fun φ θ hClose m hm t ht => ?_⟩
  have hmK := hTrap φ hm
  have htK := hTrap θ ht
  have hSame (x : X) : d.dist x x ≤ q r := by
    rw [(d.eq_zero_iff x x).mpr rfl]
    exact ofBase_le_iff.mpr hr.le
  have htClose := (cutDistanceData_dist_le_iff (ofBase_le_iff.mpr hη.le)).mp
    (hW φ θ hClose t t (hKS t htK) (hKS t htK) (hSame t))
  have hmClose := (cutDistanceData_dist_le_iff (ofBase_le_iff.mpr hη.le)).mp
    (hW φ θ hClose m m (hKS m hmK) (hKS m hmK) (hSame m))
  have hCost : F φ t ≤ F φ m+q s := calc
    _ ≤ F θ t+q η := htClose.1
    _ ≤ F θ m+q η := BracketedReal.add_le_add (ht.2 m trivial) le_rfl
    _ ≤ F φ m+q η+q η := BracketedReal.add_le_add hmClose.2 le_rfl
    _ = _ := by rw [_root_.add_assoc,← ofBase_add,hηs]
  rw [d.symmetric m t]
  apply FiniteMeasurablePartition.cut_le_of_not_ge
  intro hFar
  have hmLocal : m ∈ cutArgminSet (F φ) K := by rwa [hLocalEq φ]
  have hGap := hSep (F φ) ⟨φ,rfl⟩ m hmLocal t htK hFar
  have h := BracketedReal.add_le_add (hGap.trans hCost) (le_rfl : -F φ m ≤ -F φ m)
  have h' : q δ ≤ q s := calc
    _ = (F φ m+q δ)+(-F φ m) := by abel
    _ ≤ (F φ m+q s)+(-F φ m) := h
    _ = _ := by abel
  exact (not_le_of_gt hsδ) (ofBase_le_iff.mp h')

/-- Every supplied population minimizer map is continuous in the actual
native compact-open topology. No map is extracted from existence. -/
theorem centered_meanSelector_continuous (em : ∀ P : Prop, P ∨ ¬ P)
    (μ : CutMeasure X) (hProb : μ.total = 1) (d : DistanceData C X)
    (hBorel : BorelCompatible d) (hProper : ProperMetric d)
    (Ψ : Set (C → C)) (hne : Ψ.Nonempty)
    (hΨ : ∀ φ ∈ Ψ, AdmissibleLoss φ) (hCompact : HasLossOpenSubcovers.{u} Ψ) (z : X)
    (hMoment : HasCenteredMoment em μ d Ψ hne hΨ hCompact z)
    (hUnique : ∀ φ : Ψ, ∀ x ∈ cutArgminSet (centeredObjective em μ d Ψ hne hΨ hCompact z hMoment φ) univ,
      ∀ y ∈ cutArgminSet (centeredObjective em μ d Ψ hne hΨ hCompact z hMoment φ) univ, x = y)
    (m : Ψ → X) (hm : ∀ φ, m φ ∈ cutArgminSet (centeredObjective em μ d Ψ hne hΨ hCompact z hMoment φ) univ) :
    @Continuous Ψ X (lossWindowTopology Ψ) (cutDistanceTopology d) m := by
  letI : TopologicalSpace Ψ := lossWindowTopology Ψ
  letI : TopologicalSpace X := cutDistanceTopology d
  refine ⟨?_⟩
  intro U hU φ hφ
  obtain ⟨ε,hε,hBall⟩ := hU (m φ) hφ
  obtain ⟨B,hB,r,hr,hMod⟩ := centered_mean_uniform_continuity em μ hProb d hBorel hProper Ψ hne hΨ hCompact z hMoment hUnique ε hε
  exact ⟨B,hB,r,hr,fun θ hθ => hBall (m θ) ((d.symmetric _ _).trans_le (hMod θ φ hθ (m θ) (hm θ) (m φ) (hm φ)))⟩

variable {Ω : Type v} [MeasurableSpace Ω]

/-- Varying losses use the same observations. Only an almost-sure
compact-open convergence event for the supplied losses is added. -/
theorem centered_dataDependent_near (em : ∀ P : Prop, P ∨ ¬ P)
    (μ : CutMeasure X) (ν : CutMeasure Ω) (hProb : μ.total = 1)
    (hComplete : MeasureUniqueness.IsCompleteCutMeasure ν)
    (d : DistanceData C X) (hBorel : BorelCompatible d) (hProper : ProperMetric d)
    (Ψ : Set (C → C)) (hne : Ψ.Nonempty)
    (hΨ : ∀ φ ∈ Ψ, AdmissibleLoss φ) (hCompact : HasLossOpenSubcovers.{u} Ψ) (z : X)
    (hMoment : HasCenteredMoment em μ d Ψ hne hΨ hCompact z)
    (hUnique : ∀ φ : Ψ, ∀ x ∈ cutArgminSet (centeredObjective em μ d Ψ hne hΨ hCompact z hMoment φ) univ,
      ∀ y ∈ cutArgminSet (centeredObjective em μ d Ψ hne hΨ hCompact z hMoment φ) univ, x = y)
    (T : ℕ → Ω → X) (hT : ∀ i, Measurable (T i))
    (hMap : ∀ i, ν.map (T i) (hT i) = μ)
    (hind : ∀ i j, i ≠ j → CutEventIndependent ν (hT i) (hT j))
    (φn : Ω → ℕ → Ψ) (φlim : Ω → Ψ)
    (hLoss : ∃ L : Set Ω, ∃ hL : MeasurableSet L, ν.value L hL = 0 ∧
      ∀ ω ∉ L, LossWindowConverges (fun n => (φn ω n).val) (φlim ω).val) :
    let F := centeredObjective em μ d Ψ hne hΨ hCompact z hMoment
    ∃ E : Set Ω, ∃ hE : MeasurableSet E, ν.value E hE = 0 ∧
      ∀ ω ∉ E, ∀ ε : Q, 0 < ε → ∃ N : ℕ, ∀ n ≥ N,
        ∀ x ∈ cutArgminSet (cutEmpiricalRadialCost d (φn ω n).val (fun i => T i ω) n) univ,
          ∀ m ∈ cutArgminSet (F (φlim ω)) univ, d.dist x m ≤ q ε := by
  obtain ⟨E,hE,h0E,hNear⟩ := centered_consistency_unique em μ ν hProb hComplete d hBorel hProper Ψ hne hΨ hCompact z hMoment hUnique T hT hMap hind
  obtain ⟨L,hL,h0L,hConverges⟩ := hLoss
  refine ⟨E ∪ L,measurableSet_union hE hL,MeasureUniqueness.value_union_zero_of_em em ν hE hL h0E h0L,
    fun ω hω ε hε => ?_⟩
  obtain ⟨η,hη,hηε⟩ := UniformSimpleApproximation.exists_rational_half hε
  obtain ⟨B,hB,r,hr,hMod⟩ := centered_mean_uniform_continuity em μ hProb d hBorel hProper Ψ hne hΨ hCompact z hMoment hUnique η hη
  obtain ⟨N,hN⟩ := hNear ω (fun h => hω (Or.inl h)) η hη
  obtain ⟨J,hJ⟩ := hConverges ω (fun h => hω (Or.inr h)) B hB r hr
  refine ⟨max N J,fun n hn x hx m hm => ?_⟩
  obtain ⟨mn,hmn⟩ := (centered_populationMin_nonempty_compact em μ hProb d hBorel hProper Ψ hne hΨ hCompact z hMoment (φn ω n)).1
  have h₁ := (hN n ((le_max_left N J).trans hn)).2 (φn ω n) x hx mn hmn
  have h₂ := hMod (φn ω n) (φlim ω) (hJ n ((le_max_right N J).trans hn)) mn hmn m hm
  exact (d.triangle x mn m).trans ((BracketedReal.add_le_add h₁ h₂).trans_eq (by rw [← ofBase_add,hηε]))

/-- Literal one-sided Hausdorff convergence for data-dependent losses.
The limiting target is the unique population argmin set; no random
population minimizer function is chosen. -/
theorem centered_dataDependent_Hausdorff (em : ∀ P : Prop, P ∨ ¬ P)
    (μ : CutMeasure X) (ν : CutMeasure Ω) (hProb : μ.total = 1)
    (hComplete : MeasureUniqueness.IsCompleteCutMeasure ν)
    (d : DistanceData C X) (hBorel : BorelCompatible d) (hProper : ProperMetric d)
    (Ψ : Set (C → C)) (hne : Ψ.Nonempty)
    (hΨ : ∀ φ ∈ Ψ, AdmissibleLoss φ) (hCompact : HasLossOpenSubcovers.{u} Ψ) (z : X)
    (hMoment : HasCenteredMoment em μ d Ψ hne hΨ hCompact z)
    (hUnique : ∀ φ : Ψ, ∀ x ∈ cutArgminSet (centeredObjective em μ d Ψ hne hΨ hCompact z hMoment φ) univ,
      ∀ y ∈ cutArgminSet (centeredObjective em μ d Ψ hne hΨ hCompact z hMoment φ) univ, x = y)
    (T : ℕ → Ω → X) (hT : ∀ i, Measurable (T i))
    (hMap : ∀ i, ν.map (T i) (hT i) = μ)
    (hind : ∀ i j, i ≠ j → CutEventIndependent ν (hT i) (hT j))
    (φn : Ω → ℕ → Ψ) (φlim : Ω → Ψ)
    (hLoss : ∃ L : Set Ω, ∃ hL : MeasurableSet L, ν.value L hL = 0 ∧
      ∀ ω ∉ L, LossWindowConverges (fun n => (φn ω n).val) (φlim ω).val) :
    let F := centeredObjective em μ d Ψ hne hΨ hCompact z hMoment
    let A (ω : Ω) (n : ℕ) := cutArgminSet (cutEmpiricalRadialCost d (φn ω (n+1)).val (fun i => T i ω) (n+1)) univ
    let P (ω : Ω) := cutArgminSet (F (φlim ω)) univ
    let hA (ω : Ω) (n : ℕ) := empirical_argmin_nonempty_compact_of_admissible em d hProper (φn ω (n+1)).val
      (hΨ _ (φn ω (n+1)).property) (fun i => T i ω) (Nat.succ_pos n)
    let hP (ω : Ω) := (centered_populationMin_nonempty_compact em μ hProb d hBorel hProper Ψ hne hΨ hCompact z hMoment (φlim ω)).1
    ∃ E : Set Ω, ∃ hE : MeasurableSet E, ν.value E hE = 0 ∧
      ∀ ω ∉ E, CutConvergesTo (fun n => oneSidedHausdorff em d (A ω n) (P ω) (hA ω n).1 (hA ω n).2 (hP ω)) 0 := by
  dsimp only
  obtain ⟨E,hE,h0E,hNear⟩ := centered_dataDependent_near em μ ν hProb hComplete d hBorel hProper Ψ hne hΨ hCompact z hMoment hUnique T hT hMap hind φn φlim hLoss
  refine ⟨E,hE,h0E,fun ω hω => ?_⟩
  apply cutConvergesTo_iff_dist.mpr
  intro ε hε
  obtain ⟨N,hN⟩ := hNear ω hω ε hε
  refine ⟨N,fun n hn => ?_⟩
  let A := cutArgminSet (cutEmpiricalRadialCost d (φn ω (n+1)).val (fun i => T i ω) (n+1)) univ
  let P := cutArgminSet (centeredObjective em μ d Ψ hne hΨ hCompact z hMoment (φlim ω)) univ
  let hA := empirical_argmin_nonempty_compact_of_admissible em d hProper (φn ω (n+1)).val
    (hΨ _ (φn ω (n+1)).property) (fun i => T i ω) (Nat.succ_pos n)
  let hP := (centered_populationMin_nonempty_compact em μ hProb d hBorel hProper Ψ hne hΨ hCompact z hMoment (φlim ω)).1
  have hSmall := oneSidedHausdorff_le_of_near em d A P hA.1 hA.2 hP (fun x hx => by
    obtain ⟨m,hm⟩ := hP
    exact ⟨m,hm,hN (n+1) (hn.trans (Nat.le_succ n)) x hx m hm⟩)
  have hNonnegative := oneSidedHausdorff_nonnegative em d A P hA.1 hA.2 hP
  apply (cutDistanceData_dist_le_iff (ofBase_le_iff.mpr hε.le)).mpr
  exact ⟨by rw [_root_.zero_add]; exact hSmall,
    hNonnegative.trans (le_add_of_nonneg_right (ofBase_le_iff.mpr hε.le))⟩

end PhiMeans.ChoiceFree.PHI1
