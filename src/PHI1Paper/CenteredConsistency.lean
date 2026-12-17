module

public import PHI1Paper.CenteredLocalization
public import PHI1Paper.LossFamilySeparation
public import PHI1Paper.GlobalArgminNullAssembly

@[expose] public section

/-! # Centred consistency under the manuscript increment moment

Both alternatives are retained: a singleton family may have nonunique
population minimizers; a general compact family has unique population
minimizers. All conclusions quantify over minimizers relationally.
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

variable {X : Type u} [MeasurableSpace X]

/-- Compactness of the centred objective image in the uniform topology
on a bounded centre set. No global dominating loss is used. -/
theorem centered_contt (em : ∀ P : Prop, P ∨ ¬ P)
    (μ : CutMeasure X) (hProb : μ.total = 1) (d : DistanceData C X)
    (hBorel : BorelCompatible d) (Ψ : Set (C → C)) (hne : Ψ.Nonempty)
    (hΨ : ∀ φ ∈ Ψ, AdmissibleLoss φ) (hCompact : HasLossOpenSubcovers.{u} Ψ) (z : X)
    (hMoment : HasCenteredMoment em μ d Ψ hne hΨ hCompact z)
    (R : C) (hR : HasPositiveLowerBound R) {K : Set X}
    (hK : ∀ x ∈ K, d.dist z x ≤ R) :
    let F := centeredObjective em μ d Ψ hne hΨ hCompact z hMoment
    HasObjectiveUniformSubcovers.{u,u} K (Set.range F) ∧
      ∀ f ∈ Set.range F, CutUniformScalarModulus d K f := by
  let F := centeredObjective em μ d Ψ hne hΨ hCompact z hMoment
  constructor
  · intro I U hOpen hCover
    let V (i : I) : Set (C → C) := {φ | ∃ hφ : φ ∈ Ψ, F ⟨φ,hφ⟩ ∈ U i}
    have hVOpen (i : I) : IsLossWindowOpenIn Ψ (V i) := by
      intro φ hφ hV
      obtain ⟨_,hU⟩ := hV
      obtain ⟨η,hη,hBall⟩ := hOpen i (F ⟨φ,hφ⟩) ⟨⟨φ,hφ⟩,rfl⟩ hU
      obtain ⟨B,hB,r,hr,hW⟩ := centered_population_jointModulus em μ hProb d hBorel Ψ hne hΨ hCompact z hMoment R hR hη
      refine ⟨B,hB,r,hr,fun θ hθ hClose => ⟨hθ,?_⟩⟩
      apply hBall (F ⟨θ,hθ⟩) ⟨⟨θ,hθ⟩,rfl⟩
      intro x hx
      apply hW ⟨θ,hθ⟩ ⟨φ,hφ⟩ hClose x x (hK x hx) (hK x hx)
      rw [(d.eq_zero_iff x x).mpr rfl]
      exact ofBase_le_iff.mpr hr.le
    have hVCover : ∀ φ ∈ Ψ, ∃ i, φ ∈ V i := by
      intro φ hφ
      obtain ⟨i,hi⟩ := hCover (F ⟨φ,hφ⟩) ⟨⟨φ,hφ⟩,rfl⟩
      exact ⟨i,hφ,hi⟩
    obtain ⟨L,hL⟩ := hCompact I V hVOpen hVCover
    refine ⟨L,fun f hf => ?_⟩
    obtain ⟨φ,rfl⟩ := hf
    obtain ⟨i,hi,_,hU⟩ := hL φ.val φ.property
    exact ⟨i,hi,hU⟩
  · intro f hf
    obtain ⟨φ,rfl⟩ := hf
    exact centeredObjective_uniformScalarModulus em μ hProb d hBorel Ψ hne hΨ hCompact z hMoment φ R hR hK

variable {Ω : Type v} [MeasurableSpace Ω]

/-- The compact-uniform law expressed in terms of the canonical actual
centred objective; its absolute-integral proof arguments are irrelevant. -/
theorem centered_compactLaw (em : ∀ P : Prop, P ∨ ¬ P)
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
      ∀ ω ∉ E, CutUniformConvergenceOn univ
        (fun n (p : Ψ × K) => cutAverage (fun i => centeredIntegrand d p.1.val z p.2.val (T i ω)) n)
        (fun p => centeredObjective em μ d Ψ hne hΨ hCompact z hMoment p.1 p.2.val) := by
  obtain ⟨_,E,hE,h0E,hLaw⟩ := centered_compactGC em μ ν hProb hComplete d hBorel Ψ hne hΨ hCompact z R hR.nonneg
    hK hKC (hMoment R hR) T hT hMap hind
  exact ⟨E,hE,h0E,hLaw⟩

/-- Uniform consistency for a compact loss family with unique population
minima. The common event and time are independent of the loss. -/
theorem centered_consistency_unique (em : ∀ P : Prop, P ∨ ¬ P)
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
    (hind : ∀ i j, i ≠ j → CutEventIndependent ν (hT i) (hT j)) :
    let F := centeredObjective em μ d Ψ hne hΨ hCompact z hMoment
    ∃ E : Set Ω, ∃ hE : MeasurableSet E, ν.value E hE = 0 ∧
      ∀ ω ∉ E, ∀ ε : Q, 0 < ε → ∃ N : ℕ, ∀ n ≥ N, 0 < n ∧
        ∀ φ : Ψ, ∀ x ∈ cutArgminSet (cutEmpiricalRadialCost d φ.val (fun i => T i ω) n) univ,
          ∀ m ∈ cutArgminSet (F φ) univ, d.dist x m ≤ q ε := by
  let F := centeredObjective em μ d Ψ hne hΨ hCompact z hMoment
  let G (ω : Ω) (n : ℕ) (φ : Ψ) (x : X) := cutAverage (fun i => centeredIntegrand d φ.val z x (T i ω)) n
  have hM (φ : Ψ) := centered_populationMin_nonempty_compact em μ hProb d hBorel hProper Ψ hne hΨ hCompact z hMoment φ
  have hz (φ : Ψ) : F φ z = 0 := centeredObjective_anchor_zero em μ d Ψ hne hΨ hCompact z hMoment φ
  have hGz (ω : Ω) (n : ℕ) (φ : Ψ) : G ω n φ z = 0 := by
    change cutAverage (fun i => centeredIntegrand d φ.val z z (T i ω)) n = 0
    rw [centeredEmpirical_eq_sub,sub_self]
  obtain ⟨R,hPop,E,hE,h0E,hEmp⟩ := centered_commonSublevels em μ ν hProb d hBorel Ψ hne hΨ hCompact z hMoment 0 T hT hMap hind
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
  let B := q ((R+1 : ℕ) : Q)+1
  have hB : HasPositiveLowerBound B := one_pos.mono (le_add_of_nonneg_left (integer_nonnegative (R+1)))
  have hKB : ∀ x ∈ K, d.dist z x ≤ B := fun x hx => hx.trans (le_add_of_nonneg_right one_pos.nonneg)
  obtain ⟨hImage,hMod⟩ := centered_contt em μ hProb d hBorel Ψ hne hΨ hCompact z hMoment B hB hKB
  obtain ⟨A,hA,h0A,hLaw⟩ := centered_compactLaw em μ ν hProb hComplete d hBorel Ψ hne hΨ hCompact z hMoment B hB hKB hKC T hT hMap hind
  refine ⟨E ∪ A,measurableSet_union hE hA,MeasureUniqueness.value_union_zero_of_em em ν hE hA h0E h0A,
    fun ω hω ε hε => ?_⟩
  have hωE : ω ∉ E := fun h => hω (Or.inl h)
  have hωA : ω ∉ A := fun h => hω (Or.inr h)
  obtain ⟨δ,hδ,hSep⟩ := epi em d hKC (Set.range F) hImage hMod hUniqueK hε
  obtain ⟨s,hs,hsδ⟩ := exists_between hδ
  obtain ⟨η,hη,hηs⟩ := UniformSimpleApproximation.exists_rational_half hs
  have hη0 : (0 : C) ≤ q η := ofBase_le_iff.mpr hη.le
  obtain ⟨L,hL⟩ := hEmp ω hωE
  obtain ⟨N,hN⟩ := hLaw ω hωA η hη
  refine ⟨max L N,fun n hn => ⟨(hL n ((le_max_left _ _).trans hn)).1,?_⟩⟩
  intro φ x hx m hm
  have hxG : x ∈ cutArgminSet (G ω n φ) univ := by
    rw [show cutArgminSet (G ω n φ) univ = cutArgminSet (cutEmpiricalRadialCost d φ.val (fun i => T i ω) n) univ from
      centeredEmpirical_argmin_eq d φ.val z (fun i => T i ω) n univ]
    exact hx
  have hxK := (hL n ((le_max_left _ _).trans hn)).2 φ x ((hxG.2 z trivial).trans_eq (hGz ω n φ))
  have hmK := hTrap φ hm
  have hmMin : m ∈ cutArgminSet (F φ) K := by rwa [hLocalEq φ]
  have hX := ((cutDistanceData_dist_le_iff hη0).mp (hN n ((le_max_right _ _).trans hn) (φ,⟨x,hxK⟩) trivial)).2
  have hY := ((cutDistanceData_dist_le_iff hη0).mp (hN n ((le_max_right _ _).trans hn) (φ,⟨m,hmK⟩) trivial)).1
  have hClose : F φ x ≤ F φ m+q s := calc
    _ ≤ G ω n φ x+q η := hX
    _ ≤ G ω n φ m+q η := BracketedReal.add_le_add (hxG.2 m trivial) le_rfl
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

/-- Fixed-loss centred consistency allows a nonunique population mean
set. A compact family containing the fixed loss supplies its moment. -/
theorem centered_consistency_fixed (em : ∀ P : Prop, P ∨ ¬ P)
    (μ : CutMeasure X) (ν : CutMeasure Ω) (hProb : μ.total = 1)
    (hComplete : MeasureUniqueness.IsCompleteCutMeasure ν)
    (d : DistanceData C X) (hBorel : BorelCompatible d) (hProper : ProperMetric d)
    (Ψ : Set (C → C)) (hne : Ψ.Nonempty)
    (hΨ : ∀ φ ∈ Ψ, AdmissibleLoss φ) (hCompact : HasLossOpenSubcovers.{u} Ψ) (z : X)
    (hMoment : HasCenteredMoment em μ d Ψ hne hΨ hCompact z) (φ : Ψ)
    (T : ℕ → Ω → X) (hT : ∀ i, Measurable (T i))
    (hMap : ∀ i, ν.map (T i) (hT i) = μ)
    (hind : ∀ i j, i ≠ j → CutEventIndependent ν (hT i) (hT j)) :
    let F := centeredObjective em μ d Ψ hne hΨ hCompact z hMoment φ
    ∃ E : Set Ω, ∃ hE : MeasurableSet E, ν.value E hE = 0 ∧
      ∀ ω ∉ E, ∀ ε : Q, 0 < ε → ∃ N : ℕ, ∀ n ≥ N,
        ∀ x ∈ cutArgminSet (cutEmpiricalRadialCost d φ.val (fun i => T i ω) n) univ,
          ∃ m ∈ cutArgminSet F univ, d.dist x m ≤ q ε := by
  let F := centeredObjective em μ d Ψ hne hΨ hCompact z hMoment φ
  let G (ω : Ω) (n : ℕ) (x : X) := cutAverage (fun i => centeredIntegrand d φ.val z x (T i ω)) n
  have hz : F z = 0 := centeredObjective_anchor_zero em μ d Ψ hne hΨ hCompact z hMoment φ
  have hGz (ω : Ω) (n : ℕ) : G ω n z = 0 := by
    change cutAverage (fun i => centeredIntegrand d φ.val z z (T i ω)) n = 0
    rw [centeredEmpirical_eq_sub,sub_self]
  obtain ⟨R,hPop,E,hE,h0E,hEmp⟩ := centered_commonSublevels em μ ν hProb d hBorel Ψ hne hΨ hCompact z hMoment 0 T hT hMap hind
  let K := cutIntegerClosedBall d z R
  have hKC : HasFiniteCutOpenSubcovers.{u,u} d K := hProper z R
  have hSub : ∀ x, F x ≤ F z → x ∈ K := fun x hx => hPop φ x (hx.trans_eq hz)
  have hzK : z ∈ K := hSub z le_rfl
  let B := q ((R+1 : ℕ) : Q)+1
  have hB : HasPositiveLowerBound B := one_pos.mono (le_add_of_nonneg_left (integer_nonnegative (R+1)))
  have hKB : ∀ x ∈ K, d.dist z x ≤ B := fun x hx => hx.trans (le_add_of_nonneg_right one_pos.nonneg)
  have hMod := centeredObjective_uniformScalarModulus em μ hProb d hBorel Ψ hne hΨ hCompact z hMoment φ B hB hKB
  obtain ⟨A,hA,h0A,hLaw⟩ := centered_compactLaw em μ ν hProb hComplete d hBorel Ψ hne hΨ hCompact z hMoment B hB hKB hKC T hT hMap hind
  have hU : ∃ A : Set Ω, ∃ hA : MeasurableSet A, ν.value A hA = 0 ∧
      ∀ ω ∉ A, CutUniformConvergenceOn K (G ω) F := by
    refine ⟨A,hA,h0A,fun ω hω ε hε => ?_⟩
    obtain ⟨N,hN⟩ := hLaw ω hω ε hε
    exact ⟨N,fun n hn x hx => hN n hn (φ,⟨x,hx⟩) trivial⟩
  have hErr : ∀ η : Q, 0 < η → ∃ N : ℕ, ∀ n ≥ N, (0 : C) ≤ q η :=
    fun η hη => ⟨0,fun _ _ => ofBase_le_iff.mpr hη.le⟩
  have hTrap : ∃ E : Set Ω, ∃ hE : MeasurableSet E, ν.value E hE = 0 ∧
      ∀ ω ∉ E, ∃ N : ℕ, ∀ n ≥ N, ∀ x : X,
        IsCutApproximateMinOn (G ω n) univ x 0 → x ∈ K := by
    refine ⟨E,hE,h0E,fun ω hω => ?_⟩
    obtain ⟨N,hN⟩ := hEmp ω hω
    refine ⟨N,fun n hn x hx => (hN n hn).2 φ x ?_⟩
    have H := hx.2 z trivial
    rwa [_root_.add_zero,hGz] at H
  obtain ⟨A',hA',h0A',hNear⟩ := cutGlobalApproximateMin_almostSure_near_argmin_of_separate_nullEvents
    ν em d hKC hMod z hzK hSub (G := G) hErr hU hTrap
  refine ⟨A',hA',h0A',fun ω hω ε hε => ?_⟩
  obtain ⟨N,hN⟩ := hNear ω hω ε hε
  refine ⟨N,fun n hn x hx => hN n hn x ?_⟩
  have hxG : x ∈ cutArgminSet (G ω n) univ := by
    rw [show cutArgminSet (G ω n) univ = cutArgminSet (cutEmpiricalRadialCost d φ.val (fun i => T i ω) n) univ from
      centeredEmpirical_argmin_eq d φ.val z (fun i => T i ω) n univ]
    exact hx
  exact ⟨hxG.1,fun y hy => by rw [_root_.add_zero]; exact hxG.2 y hy⟩

/-- The two alternatives in the article's centred consistency theorem,
including the singleton case with a nonunique mean set. -/
theorem centered_consistency_relational (em : ∀ P : Prop, P ∨ ¬ P)
    (μ : CutMeasure X) (ν : CutMeasure Ω) (hProb : μ.total = 1)
    (hComplete : MeasureUniqueness.IsCompleteCutMeasure ν)
    (d : DistanceData C X) (hBorel : BorelCompatible d) (hProper : ProperMetric d)
    (Ψ : Set (C → C)) (hne : Ψ.Nonempty)
    (hΨ : ∀ φ ∈ Ψ, AdmissibleLoss φ) (hCompact : HasLossOpenSubcovers.{u} Ψ) (z : X)
    (hMoment : HasCenteredMoment em μ d Ψ hne hΨ hCompact z)
    (hRegular : Ψ.Subsingleton ∨ (∀ φ : Ψ,
      ∀ x ∈ cutArgminSet (centeredObjective em μ d Ψ hne hΨ hCompact z hMoment φ) univ,
      ∀ y ∈ cutArgminSet (centeredObjective em μ d Ψ hne hΨ hCompact z hMoment φ) univ, x = y))
    (T : ℕ → Ω → X) (hT : ∀ i, Measurable (T i))
    (hMap : ∀ i, ν.map (T i) (hT i) = μ)
    (hind : ∀ i j, i ≠ j → CutEventIndependent ν (hT i) (hT j)) :
    let F := centeredObjective em μ d Ψ hne hΨ hCompact z hMoment
    ∃ E : Set Ω, ∃ hE : MeasurableSet E, ν.value E hE = 0 ∧
      ∀ ω ∉ E, ∀ ε : Q, 0 < ε → ∃ N : ℕ, ∀ n ≥ N,
        ∀ φ : Ψ, ∀ x ∈ cutArgminSet (cutEmpiricalRadialCost d φ.val (fun i => T i ω) n) univ,
          ∃ m ∈ cutArgminSet (F φ) univ, d.dist x m ≤ q ε := by
  rcases hRegular with hSingle | hUnique
  · obtain ⟨φ,hφ⟩ := hne
    have hne' : Ψ.Nonempty := ⟨φ,hφ⟩
    let φ₀ : Ψ := ⟨φ,hφ⟩
    obtain ⟨E,hE,h0E,hNear⟩ := centered_consistency_fixed em μ ν hProb hComplete d hBorel hProper Ψ hne' hΨ hCompact z hMoment φ₀ T hT hMap hind
    refine ⟨E,hE,h0E,fun ω hω ε hε => ?_⟩
    obtain ⟨N,hN⟩ := hNear ω hω ε hε
    refine ⟨N,fun n hn θ x hx => ?_⟩
    have he : θ = φ₀ := Subtype.ext (hSingle θ.property φ₀.property)
    cases he
    exact hN n hn x hx
  · obtain ⟨E,hE,h0E,hNear⟩ := centered_consistency_unique em μ ν hProb hComplete d hBorel hProper Ψ hne hΨ hCompact z hMoment hUnique T hT hMap hind
    refine ⟨E,hE,h0E,fun ω hω ε hε => ?_⟩
    obtain ⟨N,hN⟩ := hNear ω hω ε hε
    refine ⟨N,fun n hn φ x hx => ?_⟩
    obtain ⟨m,hm⟩ := (centered_populationMin_nonempty_compact em μ hProb d hBorel hProper Ψ hne hΨ hCompact z hMoment φ).1
    exact ⟨m,hm,(hN n hn).2 φ x hx m hm⟩

end PhiMeans.ChoiceFree.PHI1
