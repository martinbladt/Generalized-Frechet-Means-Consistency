module

public import PHI1Paper.PopulationFamilyCompactness
public import PHI1Paper.ContinuousObjectives
public import PHI1Paper.CompactSeparation

@[expose] public section

namespace PhiMeans.ChoiceFree.PHI1
open Set BracketedReal ExtendedCutIntegral PHI1ACFree.CompactAnalysis
set_option autoImplicit false
universe u w
local notation "C" => CutReal
local notation "Q" => ConstructiveRational

variable {X : Type u}

/-- Article `contt` in the actual native space of continuous functions
on K, equipped with its constructed supremum metric. Both continuity and
the required supremum bounds are derived, rather than supplied as data. -/
theorem contt_continuousObjectives [MeasurableSpace X]
    (em : ∀ P : Prop, P ∨ ¬ P) (μ : CutMeasure X) (hProb : μ.total = 1)
    (d : DistanceData C X) (hBorel : BorelCompatible d)
    (Ψ : Set (C → C)) (ψ : C → C) (hψ : FiniteGrowthLoss ψ)
    (hΨ : ∀ φ ∈ Ψ, FiniteGrowthLoss φ)
    (hDom : ∀ φ ∈ Ψ, ∀ t, 0 ≤ t → φ t ≤ ψ t)
    (hSome : FiniteSomewhere μ d ψ) (hΨCompact : HasLossOpenSubcovers.{w} Ψ)
    {K : Set X} (hCompact : HasFiniteCutOpenSubcovers.{u,u} d K) (hKne : K.Nonempty) :
    let hFin := family_finiteAt em μ d Ψ ψ hψ hSome hDom
    let F (φ : Ψ) := finiteObjective em μ d φ.val (hΨ φ.val φ.property).admissible (hFin φ)
    HasFiniteCutOpenSubcovers.{u,w} (continuousObjectiveDistanceData em d hCompact hKne)
      (continuousObjectiveRestrictions d K (Set.range F)) := by
  let hFin := family_finiteAt em μ d Ψ ψ hψ hSome hDom
  let F (φ : Ψ) := finiteObjective em μ d φ.val (hΨ φ.val φ.property).admissible (hFin φ)
  have H := contt em μ hProb d hBorel Ψ ψ hψ hΨ hDom hSome hΨCompact hCompact
  have hCont : ∀ f ∈ Set.range F, CutContinuousOn d K f :=
    fun f hf => uniformScalarModulus_cutContinuousOn d (H.2 f hf)
  exact (hasFiniteCutOpenSubcovers_continuousObjectiveRestrictions_iff
    em d hCompact hKne (Set.range F) hCont).mpr H.1

/-- Article `epi` with compactness in the actual supremum metric on C(K)
and the literal extended nested separation infimum. Empty competitor
sets have the previously proved +infinity interpretation. -/
theorem epi_continuousObjectives (em : ∀ P : Prop, P ∨ ¬ P)
    (d : DistanceData C X) {K : Set X}
    (hCompact : HasFiniteCutOpenSubcovers.{u,u} d K) (hKne : K.Nonempty)
    (A : Set (X → C)) (hCont : ∀ f ∈ A, CutContinuousOn d K f)
    (hA : HasFiniteCutOpenSubcovers.{u,u} (continuousObjectiveDistanceData em d hCompact hKne)
      (continuousObjectiveRestrictions d K A))
    (hUnique : ∀ f ∈ A, UniqueMinOn K f)
    {ε : C} (hε : HasPositiveLowerBound ε) :
    (0 : Q) ∈ compactFamilySeparation d K A ε :=
  epi_extended em d hCompact A
    ((hasFiniteCutOpenSubcovers_continuousObjectiveRestrictions_iff
      em d hCompact hKne A hCont).mp hA) hCont hUnique hε

end PhiMeans.ChoiceFree.PHI1
