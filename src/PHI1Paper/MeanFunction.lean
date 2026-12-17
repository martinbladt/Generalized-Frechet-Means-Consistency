module

public import PHI1Paper.OrdinaryVaryingLosses
public import PHI1Paper.CutUniqueValue

@[expose] public section

namespace PhiMeans.ChoiceFree.PHI1
open Set BracketedReal ExtendedCutIntegral
open PHI1ACFree.CompactAnalysis
set_option autoImplicit false
universe u
local notation "C" => CutReal
local notation "Q" => ConstructiveRational
local notation "q" => (ofBase : Q → C)
private local instance (priority := 2500) : IsOrderedRing Q :=
  BracketedReal.orderedRingOfStrictLinearOrder
private local instance (priority := 2500) : NoMaxOrder Q :=
  ⟨fun a => ⟨a+1,lt_add_of_pos_right a ConstructiveRational.zero_lt_fraction_one⟩⟩
private local instance (priority := 2500) : AddLeftReflectLE Q where
  le_of_add_le_add_left h := IsOrderedCancelAddMonoid.le_of_add_le_add_left _ _ _ h
private local instance (priority := 2500) : AddRightReflectLE Q where
  le_of_add_le_add_right h := IsOrderedCancelAddMonoid.le_of_add_le_add_right _ _ _ h
private local instance : IsOrderedRing C := FiniteMeasurablePartition.cutOrderedRing
private local instance (priority := 2500) : AddLeftReflectLE C where
  le_of_add_le_add_left {a _ _} h := by
    have H := BracketedReal.add_le_add (le_rfl : -a ≤ -a) h
    simpa only [← _root_.add_assoc, neg_add_cancel, _root_.zero_add] using H
private local instance (priority := 2500) : AddRightReflectLE C where
  le_of_add_le_add_right {a _ _} h := by
    have H := BracketedReal.add_le_add h (le_rfl : -a ≤ -a)
    simpa only [_root_.add_assoc, add_neg_cancel, _root_.add_zero] using H

/-! The unique population mean as an actual set-theoretic function.
Open inverse images are expressed in the original metric space X. -/
variable {X : Type u} {Ψ : Set (C → C)}

structure ContinuousMeanGraph (d : DistanceData C X) (M : Ψ → Set X)
    (G : Set (Ψ × X)) : Prop where
  function : ∀ φ, ∃! x, (φ,x) ∈ G
  graph : ∀ φ x, (φ,x) ∈ G ↔ x ∈ M φ
  continuous : ∀ U : Set X, @IsOpen X (cutDistanceTopology d) U →
    @IsOpen Ψ (lossWindowTopology Ψ) {φ | ∃ x, (φ,x) ∈ G ∧ x ∈ U}

theorem continuousMeanGraph_unique (d : DistanceData C X) (M : Ψ → Set X)
    (attain : ∀ φ, (M φ).Nonempty)
    (uniq : ∀ φ, ∀ x ∈ M φ, ∀ y ∈ M φ, x = y)
    (modulus : ∀ ε : Q, 0 < ε → ∃ B : C, 0 ≤ B ∧ ∃ r : Q, 0 < r ∧
      ∀ φ θ : Ψ, LossWindowClose φ.val θ.val B r →
      ∀ x ∈ M φ, ∀ y ∈ M θ, d.dist x y ≤ q ε) :
    ∃! G : Set (Ψ × X), ContinuousMeanGraph d M G := by
  refine ⟨{p | p.2 ∈ M p.1},⟨?_,fun _ _ => Iff.rfl,?_⟩,?_⟩
  · intro φ
    obtain ⟨x,hx⟩ := attain φ
    exact ⟨x,hx,fun y hy => uniq φ y hy x hx⟩
  · intro U hU φ hφ
    obtain ⟨x,hx,hUx⟩ := hφ
    obtain ⟨ε,hε,hball⟩ := hU x hUx
    obtain ⟨B,hB,r,hr,hmod⟩ := modulus ε hε
    refine ⟨B,hB,r,hr,fun θ hθ => ?_⟩
    obtain ⟨y,hy⟩ := attain θ
    exact ⟨y,hy,hball y ((d.symmetric _ _).trans_le (hmod θ φ hθ y hy x hx))⟩
  · intro G hG
    exact Set.ext (fun p => hG.graph p.1 p.2)

/-- Realizing a unique predicate by data is possible for set-coded points
and native real coordinates. This interface is independent of the objective. -/
def HasDescriptions (X : Type u) : Prop :=
  ∃ get : ∀ P : X → Prop, (∃! x, P x) → X, ∀ (P : X → Prop) (h : ∃! x, P x), P (get P h)

theorem set_descriptions (A : Type u) : HasDescriptions (Set A) := by
  refine ⟨fun P _ => {a | ∃ x, P x ∧ a ∈ x},fun P h => ?_⟩
  obtain ⟨x,hx,hu⟩ := h
  have he : {a | ∃ y, P y ∧ a ∈ y} = x := by
    apply Set.ext
    intro a
    constructor
    · rintro ⟨y,hy,ha⟩
      rwa [hu y hy] at ha
    · exact fun ha => ⟨x,hx,ha⟩
  exact he.symm ▸ hx

theorem subtype_descriptions (hX : HasDescriptions X) (S : Set X) : HasDescriptions S := by
  obtain ⟨get,hs⟩ := hX
  let Q' (P : S → Prop) (x : X) := ∃ h : x ∈ S, P ⟨x,h⟩
  have qu (P : S → Prop) (h : ∃! x, P x) : ∃! x, Q' P x := by
    obtain ⟨⟨x,hx⟩,hp,hu⟩ := h
    refine ⟨x,⟨hx,hp⟩,?_⟩
    rintro y ⟨hy,hpy⟩
    exact congrArg Subtype.val (hu ⟨y,hy⟩ hpy)
  have mem (P : S → Prop) (h : ∃! x, P x) : get (Q' P) (qu P h) ∈ S := by
    obtain ⟨hm,_⟩ := hs (Q' P) (qu P h)
    exact hm
  refine ⟨fun P h => ⟨get (Q' P) (qu P h),mem P h⟩,fun P h => ?_⟩
  obtain ⟨_,hp⟩ := hs (Q' P) (qu P h)
  exact hp

theorem coordinate_descriptions (I : Type u) : HasDescriptions (I → C) := by
  refine ⟨fun P h i => PHI1Paper.CutUniqueValue.imageValue P h (fun f => f i),fun P h => ?_⟩
  obtain ⟨x,hx⟩ := h.exists
  have he : (fun i => PHI1Paper.CutUniqueValue.imageValue P h (fun f => f i)) = x :=
    funext (fun i => PHI1Paper.CutUniqueValue.imageValue_eq P h (fun f => f i) x hx)
  exact Eq.mpr (congrArg P he) hx

theorem cut_descriptions : HasDescriptions C := by
  refine ⟨PHI1Paper.CutUniqueValue.ofUnique,fun P h => ?_⟩
  obtain ⟨x,hx⟩ := h.exists
  rw [PHI1Paper.CutUniqueValue.ofUnique_eq P h x hx]
  exact hx

/-- Existence and uniqueness of a continuous data-valued function whenever
the type has descriptions, with no supplied map of minimizers. -/
theorem meanFunction_of_graph (d : DistanceData C X) (M : Ψ → Set X)
    (h : ∃! G : Set (Ψ × X), ContinuousMeanGraph d M G) (hX : HasDescriptions X) :
    ∃! m : Ψ → X, (∀ φ, m φ ∈ M φ) ∧
      @Continuous Ψ X (lossWindowTopology Ψ) (cutDistanceTopology d) m := by
  obtain ⟨G,hG,_⟩ := h
  obtain ⟨get,hs⟩ := hX
  let m (φ : Ψ) := get (fun x => (φ,x) ∈ G) (hG.function φ)
  have hmem (φ : Ψ) : (φ,m φ) ∈ G := hs (fun x => (φ,x) ∈ G) (hG.function φ)
  letI : TopologicalSpace Ψ := lossWindowTopology Ψ
  letI : TopologicalSpace X := cutDistanceTopology d
  refine ⟨m,⟨fun φ => (hG.graph _ _).mp (hmem φ),⟨?_⟩⟩,?_⟩
  · intro U hU
    have he : m ⁻¹' U = {φ | ∃ x, (φ,x) ∈ G ∧ x ∈ U} := by
      apply Set.ext
      intro φ
      constructor
      · exact fun hφ => ⟨m φ,hmem φ,hφ⟩
      · rintro ⟨x,hx,hu⟩
        have e : x = m φ := (hG.function φ).unique hx (hmem φ)
        exact Eq.mp (congrArg U e) hu
    rw [he]
    exact hG.continuous U hU
  · intro n hn
    exact funext fun φ => (hG.function φ).unique ((hG.graph _ _).mpr (hn.1 φ)) (hmem φ)

variable [MeasurableSpace X]

theorem ordinary_mean_graph (em : ∀ P : Prop, P ∨ ¬ P)
    (μ : CutMeasure X) (hProb : μ.total = 1) (d : DistanceData C X)
    (hBorel : BorelCompatible d) (hProper : ProperMetric d)
    (Ψ : Set (C → C)) (hne : Ψ.Nonempty) (ψ : C → C) (hψ : FiniteGrowthLoss ψ)
    (hΨ : ∀ φ ∈ Ψ, FiniteGrowthLoss φ)
    (hDom : ∀ φ ∈ Ψ, ∀ t, 0 ≤ t → φ t ≤ ψ t)
    (hSome : FiniteSomewhere μ d ψ) (hCompact : HasLossOpenSubcovers.{u} Ψ)
    (hUnique : ∀ φ : Ψ, ∀ x ∈ meanSet μ d φ.val, ∀ y ∈ meanSet μ d φ.val, x = y) :
    ∃! G : Set (Ψ × X), ContinuousMeanGraph d (fun φ : Ψ => meanSet μ d φ.val) G :=
  continuousMeanGraph_unique d _ (fun φ => (familyMean_nonempty_compact em μ hProb d hBorel hProper Ψ ψ hψ hΨ hDom hSome φ).1)
    hUnique (ordinary_mean_uniform_continuity em μ hProb d hBorel hProper Ψ hne ψ hψ hΨ hDom hSome hCompact hUnique)

theorem ordinary_mean_function (em : ∀ P : Prop, P ∨ ¬ P)
    (μ : CutMeasure X) (hProb : μ.total = 1) (d : DistanceData C X)
    (hBorel : BorelCompatible d) (hProper : ProperMetric d)
    (Ψ : Set (C → C)) (hne : Ψ.Nonempty) (ψ : C → C) (hψ : FiniteGrowthLoss ψ)
    (hΨ : ∀ φ ∈ Ψ, FiniteGrowthLoss φ)
    (hDom : ∀ φ ∈ Ψ, ∀ t, 0 ≤ t → φ t ≤ ψ t)
    (hSome : FiniteSomewhere μ d ψ) (hCompact : HasLossOpenSubcovers.{u} Ψ)
    (hUnique : ∀ φ : Ψ, ∀ x ∈ meanSet μ d φ.val, ∀ y ∈ meanSet μ d φ.val, x = y)
    (hX : HasDescriptions X) :
    ∃! m : Ψ → X, (∀ φ, m φ ∈ (fun φ : Ψ => meanSet μ d φ.val) φ) ∧
      @Continuous Ψ X (lossWindowTopology Ψ) (cutDistanceTopology d) m :=
  meanFunction_of_graph d _ (ordinary_mean_graph em μ hProb d hBorel hProper Ψ hne ψ hψ hΨ hDom hSome hCompact hUnique) hX

theorem centered_mean_graph (em : ∀ P : Prop, P ∨ ¬ P)
    (μ : CutMeasure X) (hProb : μ.total = 1) (d : DistanceData C X)
    (hBorel : BorelCompatible d) (hProper : ProperMetric d)
    (Ψ : Set (C → C)) (hne : Ψ.Nonempty)
    (hΨ : ∀ φ ∈ Ψ, AdmissibleLoss φ) (hCompact : HasLossOpenSubcovers.{u} Ψ) (z : X)
    (hMoment : HasCenteredMoment em μ d Ψ hne hΨ hCompact z)
    (hUnique : ∀ φ : Ψ, ∀ x ∈ cutArgminSet (centeredObjective em μ d Ψ hne hΨ hCompact z hMoment φ) univ,
      ∀ y ∈ cutArgminSet (centeredObjective em μ d Ψ hne hΨ hCompact z hMoment φ) univ, x = y) :
    ∃! G : Set (Ψ × X), ContinuousMeanGraph d (fun φ : Ψ => cutArgminSet (centeredObjective em μ d Ψ hne hΨ hCompact z hMoment φ) univ) G :=
  continuousMeanGraph_unique d _ (fun φ => (centered_populationMin_nonempty_compact em μ hProb d hBorel hProper Ψ hne hΨ hCompact z hMoment φ).1)
    hUnique (centered_mean_uniform_continuity em μ hProb d hBorel hProper Ψ hne hΨ hCompact z hMoment hUnique)

theorem centered_mean_function (em : ∀ P : Prop, P ∨ ¬ P)
    (μ : CutMeasure X) (hProb : μ.total = 1) (d : DistanceData C X)
    (hBorel : BorelCompatible d) (hProper : ProperMetric d)
    (Ψ : Set (C → C)) (hne : Ψ.Nonempty)
    (hΨ : ∀ φ ∈ Ψ, AdmissibleLoss φ) (hCompact : HasLossOpenSubcovers.{u} Ψ) (z : X)
    (hMoment : HasCenteredMoment em μ d Ψ hne hΨ hCompact z)
    (hUnique : ∀ φ : Ψ, ∀ x ∈ cutArgminSet (centeredObjective em μ d Ψ hne hΨ hCompact z hMoment φ) univ,
      ∀ y ∈ cutArgminSet (centeredObjective em μ d Ψ hne hΨ hCompact z hMoment φ) univ, x = y)
    (hX : HasDescriptions X) :
    ∃! m : Ψ → X, (∀ φ, m φ ∈ (fun φ : Ψ => cutArgminSet (centeredObjective em μ d Ψ hne hΨ hCompact z hMoment φ) univ) φ) ∧
      @Continuous Ψ X (lossWindowTopology Ψ) (cutDistanceTopology d) m :=
  meanFunction_of_graph d _ (centered_mean_graph em μ hProb d hBorel hProper Ψ hne hΨ hCompact z hMoment hUnique) hX

end PhiMeans.ChoiceFree.PHI1
