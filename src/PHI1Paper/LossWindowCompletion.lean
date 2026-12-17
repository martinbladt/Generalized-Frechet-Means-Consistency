module

public import PHI1Paper.EnvelopeFiniteNets
public import PHI1Paper.CenteredVaryingLosses

@[expose] public section

/-! # Canonical completion of specified compact-open Cauchy loss sequences

The limit is defined by eventual rational lower cuts, pointwise in the
argument. Neither limits nor moduli are selected from existential data.
This file proves completeness and closedness, not the countable-product
compactness step in unrestricted Arzela--Ascoli.
-/
namespace PhiMeans.ChoiceFree.PHI1
open Set BracketedReal PHI1ACFree.CompactAnalysis
set_option autoImplicit false
local notation "C" => CutReal
local notation "Q" => ConstructiveRational
local notation "q" => (ofBase : Q → C)
private local instance : IsOrderedRing C := FiniteMeasurablePartition.cutOrderedRing
private local instance (priority := 2000) : IsOrderedRing Q :=
  BracketedReal.orderedRingOfStrictLinearOrder
private local instance (priority := 2000) : NoMaxOrder Q :=
  ⟨fun a => ⟨a+1,lt_add_of_pos_right a ConstructiveRational.zero_lt_fraction_one⟩⟩

def LossWindowCauchy (u : ℕ → C → C) : Prop :=
  ∀ R : C, 0 ≤ R → ∀ ε : Q, 0 < ε → ∃ N : ℕ,
    ∀ m ≥ N, ∀ n ≥ N, LossWindowClose (u m) (u n) R ε

theorem LossWindowCauchy.pointwise (u : ℕ → C → C) (hu : LossWindowCauchy u) (t : C) :
    IsCutCauchy (fun n => u n (posPart t)) := by
  intro ε hε
  obtain ⟨N,hN⟩ := hu (posPart t) (posPart_nonneg t) ε hε
  exact ⟨N,fun m hm n hn => ((cutDistanceData_dist_le_iff (ofBase_le_iff.mpr hε.le)).mp
    (hN m hm n hn (posPart t) (posPart_nonneg t) le_rfl)).1⟩

/-- Canonical nonnegative-domain limit, extended constantly to negative
arguments by composing with positive part. -/
def lossWindowLimit (u : ℕ → C → C) (hu : LossWindowCauchy u) : C → C :=
  fun t => limitOfCutCauchy (fun n => u n (posPart t)) (hu.pointwise u t)

theorem lossWindowLimit_pointwise (u : ℕ → C → C) (hu : LossWindowCauchy u)
    (t : C) (ht : 0 ≤ t) : CutConvergesTo (fun n => u n t) (lossWindowLimit u hu t) := by
  have H := limitOfCutCauchy_converges (hu.pointwise u t)
  simpa only [lossWindowLimit,posPart_of_nonneg ht] using H

theorem cutConvergesTo_order_limit {u v : ℕ → C} {x y : C}
    (hu : CutConvergesTo u x) (hv : CutConvergesTo v y) (h : ∀ n, u n ≤ v n) : x ≤ y := by
  have H : x ≤ y+0 := UniformSimpleApproximation.limit_le_add_of_eventual hu hv
    (fun ε hε => ⟨0,fun n _ => (h n).trans
      (by simpa only [_root_.add_zero] using le_add_of_nonneg_right (ofBase_le_iff.mpr hε.le))⟩)
  simpa only [_root_.add_zero] using H

/-- Completeness for the actual uniform-on-every-window Cauchy condition.
The sequence is supplied, but its limit and convergence are proved. -/
theorem lossWindowLimit_converges (u : ℕ → C → C) (hu : LossWindowCauchy u) :
    LossWindowConverges u (lossWindowLimit u hu) := by
  intro R hR ε hε
  obtain ⟨N,hN⟩ := hu R hR ε hε
  refine ⟨N,fun n hn t ht hRt => ?_⟩
  apply (cutDistanceData_dist_le_iff (ofBase_le_iff.mpr hε.le)).mpr
  have hLim := lossWindowLimit_pointwise u hu t ht
  have hConst := UniformSimpleApproximation.cutConvergesTo_constant (u n t)
  constructor
  · apply UniformSimpleApproximation.limit_le_add_of_eventual hConst hLim
    intro η hη
    refine ⟨N,fun m hm => ?_⟩
    exact (((cutDistanceData_dist_le_iff (ofBase_le_iff.mpr hε.le)).mp
      (hN n hn m hm t ht hRt)).1).trans
        (le_add_of_nonneg_right (ofBase_le_iff.mpr hη.le))
  · apply UniformSimpleApproximation.limit_le_add_of_eventual hLim hConst
    intro η hη
    refine ⟨N,fun m hm => ?_⟩
    exact (((cutDistanceData_dist_le_iff (ofBase_le_iff.mpr hε.le)).mp
      (hN n hn m hm t ht hRt)).2).trans
        (le_add_of_nonneg_right (ofBase_le_iff.mpr hη.le))

theorem lossWindowLimit_unique_on_nonnegative (u : ℕ → C → C) (hu : LossWindowCauchy u)
    (f : C → C) (hf : LossWindowConverges u f) (t : C) (ht : 0 ≤ t) :
    f t=lossWindowLimit u hu t := by
  have hPoint : CutConvergesTo (fun n => u n t) (f t) := by
    apply cutConvergesTo_iff_dist.mpr
    intro ε hε
    obtain ⟨N,hN⟩ := hf t ht ε hε
    exact ⟨N,fun n hn => hN n hn t ht le_rfl⟩
  exact hPoint.unique (lossWindowLimit_pointwise u hu t ht)

/-- The closed envelope class includes the possible zero/flat limits. It
does not assert that admissibility survives taking the closure. -/
def ClosedConvexEnvelopeClass (ψ : C → C) : Set (C → C) :=
  {φ | φ 0=0 ∧ HasNonnegativeCutChordConvexity φ ∧
    (∀ t, 0 ≤ t → 0 ≤ φ t) ∧
    (∀ s t, 0 ≤ s → s ≤ t → φ s ≤ φ t) ∧
    (∀ t, 0 ≤ t → φ t ≤ ψ t)}

theorem closedConvexEnvelopeClass_limit_mem (ψ : C → C) (u : ℕ → C → C)
    (hu : LossWindowCauchy u) (hMem : ∀ n, u n ∈ ClosedConvexEnvelopeClass ψ) :
    lossWindowLimit u hu ∈ ClosedConvexEnvelopeClass ψ := by
  have hPoint (t : C) (ht : 0 ≤ t) := lossWindowLimit_pointwise u hu t ht
  refine ⟨?_,?_,?_,?_,?_⟩
  · have hZero : (fun n => u n 0)=(fun _ : ℕ => (0 : C)) := funext (fun n => (hMem n).1)
    have H := hPoint 0 le_rfl
    rw [hZero] at H
    exact H.unique (UniformSimpleApproximation.cutConvergesTo_constant 0)
  · intro x y a hx hy ha ha1
    have hMix : 0 ≤ (1-a)*x+a*y := BracketedReal.add_nonneg
      (mul_nonneg (sub_nonneg.mpr ha1) hx) (mul_nonneg ha hy)
    exact cutConvergesTo_order_limit (hPoint _ hMix)
      (UniformSimpleApproximation.cutConvergesTo_add
        (UniformSimpleApproximation.cutConvergesTo_mul_left (1-a) (hPoint x hx))
        (UniformSimpleApproximation.cutConvergesTo_mul_left a (hPoint y hy)))
      (fun n => (hMem n).2.1 x y a hx hy ha ha1)
  · intro t ht
    exact cutConvergesTo_order_limit (UniformSimpleApproximation.cutConvergesTo_constant 0)
      (hPoint t ht) (fun n => (hMem n).2.2.1 t ht)
  · intro s t hs hst
    exact cutConvergesTo_order_limit (hPoint s hs) (hPoint t (hs.trans hst))
      (fun n => (hMem n).2.2.2.1 s t hs hst)
  · intro t ht
    exact cutConvergesTo_order_limit (hPoint t ht)
      (UniformSimpleApproximation.cutConvergesTo_constant (ψ t))
      (fun n => (hMem n).2.2.2.2 t ht)

/-- Every specified compact-open Cauchy sequence in the closed convex
envelope class has a canonically defined limit in the same class. -/
theorem closedConvexEnvelopeClass_sequentially_complete (ψ : C → C)
    (u : ℕ → C → C) (hMem : ∀ n, u n ∈ ClosedConvexEnvelopeClass ψ)
    (hu : LossWindowCauchy u) :
    ∃ f ∈ ClosedConvexEnvelopeClass ψ, LossWindowConverges u f :=
  ⟨lossWindowLimit u hu,closedConvexEnvelopeClass_limit_mem ψ u hu hMem,
    lossWindowLimit_converges u hu⟩

end PhiMeans.ChoiceFree.PHI1
