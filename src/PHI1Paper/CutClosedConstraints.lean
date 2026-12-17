module

public import PHI1Paper.FiniteCoordinateCompactness

@[expose] public section

/-! # Closed scalar constraints in actual native cut metrics

Arbitrary intersections and finite unions are handled directly with
propositional excluded middle and finite radius minima. No topology instance
selects a witness or a neighborhood family.
-/
namespace PHI1Paper.CutClosedConstraints
open Set PhiMeans.ChoiceFree BracketedReal PHI1ACFree.CompactAnalysis
open PHI1Paper.FiniteCoordinateCompactness
set_option autoImplicit false
universe u v
local notation "C" => CutReal
local notation "Q" => ConstructiveRational
local notation "q" => (ofBase : Q → C)
private local instance (priority := 2500) : IsOrderedRing Q :=
  BracketedReal.orderedRingOfStrictLinearOrder
private local instance (priority := 2500) : NoMaxOrder Q :=
  ⟨fun a => ⟨a+1,lt_add_of_pos_right a ConstructiveRational.zero_lt_fraction_one⟩⟩
private local instance : IsOrderedRing C := PHI1ACFree.CutScalars.orderedRing

variable {X : Type u} (d : DistanceData C X)

def ClosedPredicate (P : X → Prop) : Prop := IsCutOpenIn d univ {x | P x}ᶜ

/-- A nonpositive scalar sublevel is closed using an actual scalar modulus. -/
theorem nonpositive (em : ∀ P : Prop, P ∨ ¬P) {f : X → C}
    (hf : CutUniformScalarModulus d univ f) : ClosedPredicate d (fun x => f x≤0) := by
  intro x _ hx
  have hp : HasPositiveLowerBound (f x) := by
    rcases em (HasPositiveLowerBound (f x)) with h | h
    · exact h
    · apply False.elim
      apply hx
      intro r hr
      rcases lt_or_ge r 0 with hr0 | hr0
      · exact hr0
      · obtain ⟨s,hrs,hs⟩ := (f x).rounded hr
        exact (h ⟨s,hr0.trans_lt hrs,hs⟩).elim
  obtain ⟨ε,hε,hxε⟩ := hp
  obtain ⟨δ,hδ,hMod⟩ := hf ε hε
  refine ⟨δ,hδ,fun y _ hxy hy => ?_⟩
  have H := (hMod x trivial y trivial hxy).trans
    (BracketedReal.add_le_add hy (le_rfl : q ε≤q ε))
  rw [_root_.zero_add] at H
  exact lt_irrefl ε (H ε hxε)

/-- Closed predicates are preserved by conjunction. -/
theorem and_closed (em : ∀ P : Prop, P ∨ ¬P) {P R : X → Prop}
    (hP : ClosedPredicate d P) (hQ : ClosedPredicate d R) :
    ClosedPredicate d (fun x => P x ∧ R x) := by
  intro x _ hx
  rcases em (P x) with hPx | hPx
  · obtain ⟨δ,hδ,hLocal⟩ := hQ x trivial (fun hQx => hx ⟨hPx,hQx⟩)
    exact ⟨δ,hδ,fun y _ hxy hy => hLocal y trivial hxy hy.2⟩
  · obtain ⟨δ,hδ,hLocal⟩ := hP x trivial hPx
    exact ⟨δ,hδ,fun y _ hxy hy => hLocal y trivial hxy hy.1⟩

/-- The union of two closed predicates is closed, with one finite minimum. -/
theorem or_closed {P R : X → Prop}
    (hP : ClosedPredicate d P) (hQ : ClosedPredicate d R) :
    ClosedPredicate d (fun x => P x ∨ R x) := by
  intro x _ hx
  obtain ⟨a,ha,hA⟩ := hP x trivial (fun h => hx (Or.inl h))
  obtain ⟨b,hb,hB⟩ := hQ x trivial (fun h => hx (Or.inr h))
  refine ⟨min a b,lt_min ha hb,fun y _ hxy hy => ?_⟩
  rcases hy with hy | hy
  · exact hA y trivial (hxy.trans (ofBase_le_iff.mpr (min_le_left _ _))) hy
  · exact hB y trivial (hxy.trans (ofBase_le_iff.mpr (min_le_right _ _))) hy

/-- The full intersection of any supplied family of closed predicates is
closed. Excluded middle finds one violated condition inside a proposition. -/
theorem forall_closed (em : ∀ P : Prop, P ∨ ¬P) {I : Type v} {P : I → X → Prop}
    (hP : ∀ i, ClosedPredicate d (P i)) : ClosedPredicate d (fun x => ∀ i,P i x) := by
  intro x _ hx
  have hFail : ∃ i, ¬P i x := by
    rcases em (∃ i, ¬P i x) with h | h
    · exact h
    · exact (hx (fun i => (em (P i x)).elim id (fun hi => (h ⟨i,hi⟩).elim))).elim
  obtain ⟨i,hi⟩ := hFail
  obtain ⟨δ,hδ,hLocal⟩ := hP i x trivial hi
  exact ⟨δ,hδ,fun y _ hxy hy => hLocal y trivial hxy (hy i)⟩

/-- Definitional variants and proved pointwise equivalents share closedness. -/
theorem congr_closed {P R : X → Prop} (h : ∀ x,P x↔R x)
    (hP : ClosedPredicate d P) : ClosedPredicate d R := by
  intro x _ hx
  obtain ⟨δ,hδ,hLocal⟩ := hP x trivial (fun hp => hx ((h x).mp hp))
  exact ⟨δ,hδ,fun y _ hxy hy => hLocal y trivial hxy ((h y).mpr hy)⟩

/-- Metric scalar moduli imply the one-sided modulus used by the closed
sublevel proof. -/
theorem scalar_modulus_of_metric {f : X → C}
    (hf : MetricModulus d cutDistanceData univ f) : CutUniformScalarModulus d univ f := by
  intro ε hε
  obtain ⟨δ,hδ,hMod⟩ := hf ε hε
  exact ⟨δ,hδ,fun x hx y hy hxy =>
    ((cutDistanceData_dist_le_iff (ofBase_le_iff.mpr hε.le)).mp (hMod x hx y hy hxy)).1⟩

/-- Two opposed nonpositive constraints give the exact zero set. -/
theorem zero (em : ∀ P : Prop, P ∨ ¬P) {f : X → C}
    (hf : CutUniformScalarModulus d univ f)
    (hnf : CutUniformScalarModulus d univ (fun x => -f x)) :
    ClosedPredicate d (fun x => f x=0) := by
  apply congr_closed d (P := fun x => f x≤0 ∧ -f x≤0)
  · intro x
    constructor
    · intro h
      exact BracketedReal.le_antisymm h.1 (neg_nonpos.mp h.2)
    · intro h
      rw [h,neg_zero]
      exact ⟨le_rfl,le_rfl⟩
  · exact and_closed d em (nonpositive d em hf) (nonpositive d em hnf)

end PHI1Paper.CutClosedConstraints
