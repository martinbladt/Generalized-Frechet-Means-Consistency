module

public import PHI1Paper.Native.ChoiceFreeCutCanonicalFiniteApproximation
@[expose] public section

/-! # Uniform laws on a supplied complete probability space

The countable union is taken over canonical failure events.  Each such event
is contained in some measurable null set.  Completeness makes the canonical
event itself measurable, without selecting a countable family of null covers.
Consequently finite-time uniform-deviation measurability is unnecessary.

The measure and its completeness are supplied.  This file does not construct
the completion of an arbitrary measure, and does not assert completeness of
the Borel sigma algebra.  All classical logic is an explicit proposition.
-/

namespace PhiMeans.ChoiceFree.MeasureUniqueness

open Set BracketedReal
set_option autoImplicit false
local notation "C" => CutReal
local notation "Q" => ConstructiveRational
local notation "q" => (ofBase : Q → C)

variable {Ω Θ ι : Type*} [MeasurableSpace Ω]

/-- Completeness of a supplied finite cut-valued measure: every subset of a
measurable null set is measurable.  The null value follows by monotonicity. -/
def IsCompleteCutMeasure (ν : CutMeasure Ω) : Prop :=
  ∀ (E : Set Ω) (hE : MeasurableSet E), ν.value E hE = 0 →
    ∀ B : Set Ω, B ⊆ E → MeasurableSet B

/-- Separate existential null covers suffice to make a canonical family
measurable on a complete measure space.  Only proofs, not selected sets, are
assembled into a function. -/
theorem measurable_of_nullCover_of_complete
    (ν : CutMeasure Ω) (hComplete : IsCompleteCutMeasure ν) {B : Set Ω}
    (hCover : ∃ E : Set Ω, ∃ hE : MeasurableSet E,
      ν.value E hE = 0 ∧ B ⊆ E) : MeasurableSet B := by
  obtain ⟨E, hE, hZero, hSub⟩ := hCover
  exact hComplete E hE hZero B hSub

/-- A canonical countable union of separately null-covered sets is null on
a complete measure space.  No sequence of choices of covering sets occurs. -/
theorem canonicalNullUnion_of_complete
    (em : ∀ P : Prop, P ∨ ¬ P) (ν : CutMeasure Ω)
    (hComplete : IsCompleteCutMeasure ν) (B : ℕ → Set Ω)
    (hCover : ∀ k, ∃ E : Set Ω, ∃ hE : MeasurableSet E,
      ν.value E hE = 0 ∧ B k ⊆ E) :
    ∃ hB : MeasurableSet (⋃ k, B k), ν.value (⋃ k, B k) hB = 0 := by
  have hB (k : ℕ) : MeasurableSet (B k) :=
    measurable_of_nullCover_of_complete ν hComplete (hCover k)
  exact ⟨MeasurableSpace.measurableSet_iUnion _ B hB,
    canonicalNullUnion_of_pointwise_nullCover em ν B hB hCover⟩

/-- Abstract final step for a uniform law: separate null covers of the
canonical rational-accuracy limsup events produce one measurable null event.
No measurability is imposed on the finite-time suprema over parameters. -/
theorem uniform_cut_limit_of_limsup_nullCovers_of_complete
    (em : ∀ P : Prop, P ∨ ¬ P) (ν : CutMeasure Ω)
    (hComplete : IsCompleteCutMeasure ν)
    {active : Set Θ} {F : ℕ → Ω → Θ → C} {limit : Θ → C}
    (hCover : ∀ k : ℕ, ∃ E : Set Ω, ∃ hE : MeasurableSet E,
      ν.value E hE = 0 ∧
        infinitelyOftenEvent (uniformDeviationEvent active F limit (natReciprocal k)) ⊆ E) :
    ∃ E : Set Ω, ∃ hE : MeasurableSet E, ν.value E hE = 0 ∧
      ∀ ω ∉ E, CutUniformConvergenceOn active (fun n θ => F n ω θ) limit := by
  let B (k : ℕ) :=
    infinitelyOftenEvent (uniformDeviationEvent active F limit (natReciprocal k))
  obtain ⟨hB, hZero⟩ := canonicalNullUnion_of_complete em ν hComplete B hCover
  refine ⟨⋃ k, B k, hB, hZero, ?_⟩
  intro ω hω ε hε
  obtain ⟨k, hk⟩ := exists_mul_natReciprocal_lt 1 hε
  have hkε : natReciprocal k ≤ ε := by
    simpa only [one_mul] using (hk k le_rfl).le
  have hOutside : ω ∉ B k := fun h => hω (Set.mem_iUnion.mpr ⟨k, h⟩)
  obtain ⟨N, hN⟩ := eventually_not_mem_infinitelyOften_of_em em
    (uniformDeviationEvent active F limit (natReciprocal k)) hOutside
  refine ⟨N, fun n hn θ hθ => ?_⟩
  have he : cutDistanceData.dist (F n ω θ) (limit θ) ≤ q (natReciprocal k) := by
    rcases em (cutDistanceData.dist (F n ω θ) (limit θ) ≤ q (natReciprocal k)) with h | h
    · exact h
    · exact (hN n hn ⟨θ, hθ, h⟩).elim
  exact he.trans (ofBase_le_iff.mpr hkε)

/-- Finite actual parameter approximations imply a common uniform law on a
complete measure space.  This removes the finite-time uniform-event
measurability hypothesis from the corresponding canonical-event theorem. -/
theorem uniform_cut_limit_of_finiteApproximation_of_complete
    (em : ∀ P : Prop, P ∨ ¬ P) (ν : CutMeasure Ω)
    (hComplete : IsCompleteCutMeasure ν)
    {active : Set Θ} {F : ℕ → Ω → Θ → C} {limit : Θ → C}
    (hpoint : ∀ θ ∈ active, ∃ E : Set Ω, ∃ hE : MeasurableSet E,
      ν.value E hE = 0 ∧ ∀ ω ∉ E, CutConvergesTo (fun n => F n ω θ) (limit θ))
    (hApprox : ∀ η : Q, 0 < η → ∃ L : List active,
      ∃ E : Set Ω, ∃ hE : MeasurableSet E, ν.value E hE = 0 ∧
      ∀ ω ∉ E, ∃ N : ℕ, ∀ n ≥ N, ∀ θ ∈ active, ∃ t ∈ L,
        cutDistanceData.dist (F n ω θ) (F n ω t.val) ≤ q η ∧
        cutDistanceData.dist (limit t.val) (limit θ) ≤ q η) :
    ∃ E : Set Ω, ∃ hE : MeasurableSet E, ν.value E hE = 0 ∧
      ∀ ω ∉ E, CutUniformConvergenceOn active (fun n θ => F n ω θ) limit := by
  apply uniform_cut_limit_of_limsup_nullCovers_of_complete em ν hComplete
  intro k
  exact exists_nullCover_uniformDeviation_of_finiteApproximation em ν hpoint hApprox
    (natReciprocal k) (natReciprocal_pos k)

/-- The same completion argument removes uniform-event measurability from
finite-bracketing laws, including uncountably indexed parameter classes. -/
theorem uniform_cut_limit_of_finite_brackets_of_complete
    (em : ∀ P : Prop, P ∨ ¬ P) (ν : CutMeasure Ω)
    (hComplete : IsCompleteCutMeasure ν)
    {active : Set Θ} {F : ℕ → Ω → Θ → C} {limit : Θ → C}
    (test : ℕ → Ω → ι → C) (target : ι → C)
    (hpoint : ∀ i : ι, ∃ E : Set Ω, ∃ hE : MeasurableSet E,
      ν.value E hE = 0 ∧ ∀ ω ∉ E, CutConvergesTo (fun n => test n ω i) (target i))
    (hbrackets : ∀ η : Q, 0 < η → ∃ L : List (ι × ι), ∀ θ ∈ active,
      ∃ p ∈ L, target p.1 ≤ limit θ ∧ limit θ ≤ target p.2 ∧
        target p.2 ≤ target p.1 + q η ∧
        ∀ n ω, test n ω p.1 ≤ F n ω θ ∧ F n ω θ ≤ test n ω p.2) :
    ∃ E : Set Ω, ∃ hE : MeasurableSet E, ν.value E hE = 0 ∧
      ∀ ω ∉ E, CutUniformConvergenceOn active (fun n θ => F n ω θ) limit := by
  apply uniform_cut_limit_of_limsup_nullCovers_of_complete em ν hComplete
  intro k
  exact exists_nullCover_uniformDeviation_limsup em ν test target hpoint
    (natReciprocal k) (natReciprocal_pos k) hbrackets

end PhiMeans.ChoiceFree.MeasureUniqueness
