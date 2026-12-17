module
public import Mathlib.SetTheory.ZFC.Basic
public import PHI1Paper.MeanFunction
@[expose] public section

namespace PhiMeans.ChoiceFree.PHI1
open Set BracketedReal ExtendedCutIntegral
open PHI1ACFree.CompactAnalysis
set_option autoImplicit false
universe u
local notation "C" => CutReal
local notation "Q" => ConstructiveRational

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

namespace SetTarget

/-- The actual elements of an arbitrary extensional set. -/
abbrev El (S : ZFSet.{u}) := {x : ZFSet.{u} // x ∈ S}

/-- Bounded definite description. Separate the matching elements of S
and take their union. This formula is well-defined even on empty input. -/
def value (S : ZFSet.{u}) (P : El S → Prop) : ZFSet.{u} :=
  ZFSet.sUnion (ZFSet.sep (fun x => ∃ h : x ∈ S, P ⟨x,h⟩) S)

theorem value_eq {S : ZFSet.{u}} {P : El S → Prop}
    (h : ∃! x, P x) {x : El S} (p : P x) : value S P=x.val := by
  apply ZFSet.ext
  intro z
  rw [value,ZFSet.mem_sUnion]
  constructor
  · rintro ⟨y,e,t⟩
    obtain ⟨_,u,f⟩ := ZFSet.mem_sep.mp e
    have q : y=x.val := congrArg Subtype.val (h.unique (show P ⟨y,u⟩ from f) p)
    exact q ▸ t
  exact fun q => ⟨x.val,ZFSet.mem_sep.mpr ⟨x.property,x.property,p⟩,q⟩

theorem in_set {S : ZFSet.{u}} {P : El S → Prop} (h : ∃! x, P x) :
    value S P ∈ S := by
  obtain ⟨x,p⟩ := h.exists
  rw [value_eq h p];exact x.property

def extract (S : ZFSet.{u}) (P : El S → Prop) (h : ∃! x, P x) : El S :=
  ⟨value S P,in_set h⟩

theorem extract_spec (S : ZFSet.{u}) (P : El S → Prop) (h : ∃! x, P x) :
    P (extract S P h) := by
  obtain ⟨x,p⟩ := h.exists
  rw [show extract S P h=x from Subtype.ext (value_eq h p)]
  exact p

theorem descriptions (S : ZFSet.{u}) : HasDescriptions (El S) :=
  ⟨extract S,extract_spec S⟩

/-- Transport along an actual presentation, with no choice of an inverse. -/
theorem presented {X : Type u} {Y : Type*} (e : X ≃ Y) (h : HasDescriptions Y) :
    HasDescriptions X := by
  obtain ⟨g,hg⟩ := h
  have one (P : X → Prop) (p : ∃! x, P x) : ∃! y, P (e.symm y) := by
    obtain ⟨x,q,t⟩ := p
    refine ⟨e x,by change P (e.symm (e x));rw [e.symm_apply_apply];exact q,?_⟩
    intro y r
    exact e.symm.injective ((t (e.symm y) r).trans (e.symm_apply_apply x).symm)
  exact ⟨fun P p => e.symm (g (fun y => P (e.symm y)) (one P p)),
    fun P p => hg _ (one P p)⟩

theorem ordinary (S : ZFSet.{u}) [MeasurableSpace (El S)] (em : ∀ P : Prop, P ∨ ¬ P)
    (μ : CutMeasure (El S)) (hProb : μ.total = 1) (d : DistanceData C (El S))
    (hBorel : BorelCompatible d) (hProper : ProperMetric d)
    (Ψ : Set (C → C)) (hne : Ψ.Nonempty) (ψ : C → C) (hψ : FiniteGrowthLoss ψ)
    (hΨ : ∀ φ ∈ Ψ, FiniteGrowthLoss φ)
    (hDom : ∀ φ ∈ Ψ, ∀ t, 0 ≤ t → φ t ≤ ψ t)
    (hSome : FiniteSomewhere μ d ψ) (hCompact : HasLossOpenSubcovers.{u+1} Ψ)
    (hUnique : ∀ φ : Ψ, ∀ x ∈ meanSet μ d φ.val, ∀ y ∈ meanSet μ d φ.val, x = y)
    :
    ∃! m : Ψ → (El S), (∀ φ, m φ ∈ (fun φ : Ψ => meanSet μ d φ.val) φ) ∧
      @Continuous Ψ (El S) (lossWindowTopology Ψ) (cutDistanceTopology d) m :=
  meanFunction_of_graph d _ (ordinary_mean_graph em μ hProb d hBorel hProper Ψ hne ψ hψ hΨ hDom hSome hCompact hUnique) (descriptions S)

theorem centered (S : ZFSet.{u}) [MeasurableSpace (El S)] (em : ∀ P : Prop, P ∨ ¬ P)
    (μ : CutMeasure (El S)) (hProb : μ.total = 1) (d : DistanceData C (El S))
    (hBorel : BorelCompatible d) (hProper : ProperMetric d)
    (Ψ : Set (C → C)) (hne : Ψ.Nonempty)
    (hΨ : ∀ φ ∈ Ψ, AdmissibleLoss φ) (hCompact : HasLossOpenSubcovers.{u+1} Ψ) (z : (El S))
    (hMoment : HasCenteredMoment em μ d Ψ hne hΨ hCompact z)
    (hUnique : ∀ φ : Ψ, ∀ x ∈ cutArgminSet (centeredObjective em μ d Ψ hne hΨ hCompact z hMoment φ) univ,
      ∀ y ∈ cutArgminSet (centeredObjective em μ d Ψ hne hΨ hCompact z hMoment φ) univ, x = y)
    :
    ∃! m : Ψ → (El S), (∀ φ, m φ ∈ (fun φ : Ψ => cutArgminSet (centeredObjective em μ d Ψ hne hΨ hCompact z hMoment φ) univ) φ) ∧
      @Continuous Ψ (El S) (lossWindowTopology Ψ) (cutDistanceTopology d) m :=
  meanFunction_of_graph d _ (centered_mean_graph em μ hProb d hBorel hProper Ψ hne hΨ hCompact z hMoment hUnique) (descriptions S)

end SetTarget

end PhiMeans.ChoiceFree.PHI1
