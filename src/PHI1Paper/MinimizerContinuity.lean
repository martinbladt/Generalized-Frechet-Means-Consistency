module
public import PHI1Paper.SetPopulation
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

namespace Minimizers
variable {X : Type u} {Ψ : Set (C → C)}

/-- For an arbitrary carrier, the continuous map assertion for any function
specified by its minimizing property. No recovery of data from Prop occurs. -/
theorem continuous (d : DistanceData C X) (M : Ψ → Set X)
    (h : ∃! G, ContinuousMeanGraph d M G)
    (f : Ψ → X) (m : ∀ φ, f φ∈M φ) :
    @Continuous Ψ X (lossWindowTopology Ψ) (cutDistanceTopology d) f ∧
    ∀ g : Ψ → X, (∀ φ, g φ∈M φ) → g=f := by
  obtain ⟨G,t,_⟩ := h
  have a (φ : Ψ) : (φ,f φ)∈G := (t.graph _ _).mpr (m φ)
  have e (φ : Ψ) (x : X) (b : (φ,x)∈G) : x=f φ := (t.function _).unique b (a φ)
  letI : TopologicalSpace Ψ := lossWindowTopology Ψ
  letI : TopologicalSpace X := cutDistanceTopology d
  refine ⟨⟨?_⟩,fun g n => funext (fun φ => e φ _ ((t.graph _ _).mpr (n φ)))⟩
  intro U r
  have q' : f ⁻¹' U={φ | ∃ x, (φ,x)∈G ∧ x∈U} := by
    apply Set.ext
    intro φ
    refine ⟨fun v => ⟨f φ,a φ,v⟩,?_⟩
    rintro ⟨x,b,c⟩
    exact Eq.mp (congrArg U (e φ x b)) c
  rw [q']
  exact t.continuous U r

variable [MeasurableSpace X]

theorem ordinary (em : ∀ P : Prop, P ∨ ¬ P)
    (μ : CutMeasure X) (hProb : μ.total = 1) (d : DistanceData C X)
    (hBorel : BorelCompatible d) (hProper : ProperMetric d)
    (Ψ : Set (C → C)) (hne : Ψ.Nonempty) (ψ : C → C) (hψ : FiniteGrowthLoss ψ)
    (hΨ : ∀ φ ∈ Ψ, FiniteGrowthLoss φ)
    (hDom : ∀ φ ∈ Ψ, ∀ t, 0 ≤ t → φ t ≤ ψ t)
    (hSome : FiniteSomewhere μ d ψ) (hCompact : HasLossOpenSubcovers.{u} Ψ)
    (hUnique : ∀ φ : Ψ, ∀ x ∈ meanSet μ d φ.val, ∀ y ∈ meanSet μ d φ.val, x = y)
    (f : Ψ → X) (m : ∀ φ, f φ∈meanSet μ d φ.val) :
    @Continuous Ψ X (lossWindowTopology Ψ) (cutDistanceTopology d) f ∧
    ∀ g : Ψ → X, (∀ φ, g φ∈meanSet μ d φ.val) → g=f :=
  continuous d _ (ordinary_mean_graph em μ hProb d hBorel hProper Ψ hne ψ hψ hΨ hDom hSome hCompact hUnique) f m

theorem centered (em : ∀ P : Prop, P ∨ ¬ P)
    (μ : CutMeasure X) (hProb : μ.total = 1) (d : DistanceData C X)
    (hBorel : BorelCompatible d) (hProper : ProperMetric d)
    (Ψ : Set (C → C)) (hne : Ψ.Nonempty)
    (hΨ : ∀ φ ∈ Ψ, AdmissibleLoss φ) (hCompact : HasLossOpenSubcovers.{u} Ψ) (z : X)
    (hMoment : HasCenteredMoment em μ d Ψ hne hΨ hCompact z)
    (hUnique : ∀ φ : Ψ, ∀ x ∈ cutArgminSet (centeredObjective em μ d Ψ hne hΨ hCompact z hMoment φ) univ,
      ∀ y ∈ cutArgminSet (centeredObjective em μ d Ψ hne hΨ hCompact z hMoment φ) univ, x = y)
    (f : Ψ → X) (m : ∀ φ, f φ∈cutArgminSet (centeredObjective em μ d Ψ hne hΨ hCompact z hMoment φ) univ) :
    @Continuous Ψ X (lossWindowTopology Ψ) (cutDistanceTopology d) f ∧
    ∀ g : Ψ → X, (∀ φ, g φ∈cutArgminSet (centeredObjective em μ d Ψ hne hΨ hCompact z hMoment φ) univ) → g=f :=
  continuous d _ (centered_mean_graph em μ hProb d hBorel hProper Ψ hne hΨ hCompact z hMoment hUnique) f m

end Minimizers

end PhiMeans.ChoiceFree.PHI1
