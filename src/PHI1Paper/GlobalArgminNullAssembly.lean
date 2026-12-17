module

public import PHI1Paper.GlobalArgminConsistency
public import PHI1Paper.Native.ChoiceFreeCutMeasureLimitsOfEM

@[expose] public section
namespace PHI1ACFree.CompactAnalysis
open Set PhiMeans.ChoiceFree BracketedReal
set_option autoImplicit false
local notation "C" => CutReal
local notation "Q" => ConstructiveRational
local notation "q" => (ofBase : Q → C)
universe u
variable {X : Type u} {Ω : Type*} [MeasurableSpace Ω]

/-- Separate existential null exceptions for localization and uniform
convergence may be combined by one finite union. This connects the
canonical finite-approximation law to the verified set-valued argmin
comparison without any numerical cover or chosen minimizer. -/
theorem cutGlobalApproximateMin_almostSure_near_argmin_of_separate_nullEvents
    (ν : CutMeasure Ω) (em : ∀ P : Prop, P ∨ ¬ P)
    (d : DistanceData C X) {K : Set X} {F : X → C}
    (hCompact : HasFiniteCutOpenSubcovers.{u,u} d K)
    (hMod : CutUniformScalarModulus d K F)
    (anchor : X) (hAnchor : anchor ∈ K)
    (hSublevel : ∀ x, F x ≤ F anchor → x ∈ K)
    {G : Ω → ℕ → X → C} {err : ℕ → C}
    (he : ∀ η : Q, 0 < η → ∃ N : ℕ, ∀ n ≥ N, err n ≤ q η)
    (hu : ∃ E : Set Ω, ∃ hE : MeasurableSet E, ν.value E hE = 0 ∧
      ∀ ω ∉ E, CutUniformConvergenceOn K (G ω) F)
    (hTrap : ∃ H : Set Ω, ∃ hH : MeasurableSet H, ν.value H hH = 0 ∧
      ∀ ω ∉ H, ∃ N : ℕ, ∀ n ≥ N, ∀ x : X,
        IsCutApproximateMinOn (G ω n) univ x (err n) → x ∈ K) :
    ∃ E : Set Ω, ∃ hE : MeasurableSet E, ν.value E hE = 0 ∧ ∀ ω ∉ E,
      ∀ ε : Q, 0 < ε → ∃ N : ℕ, ∀ n ≥ N, ∀ x : X,
        IsCutApproximateMinOn (G ω n) univ x (err n) →
        ∃ m ∈ cutArgminSet F univ, d.dist x m ≤ q ε := by
  obtain ⟨E,hE,h0E,hgood⟩ := hu
  obtain ⟨H,hH,h0H,hgoodH⟩ := hTrap
  apply cutGlobalApproximateMin_almostSure_near_argmin_of_compact_of_em ν d hCompact hMod em
    anchor hAnchor hSublevel he
  exact ⟨E ∪ H,measurableSet_union hE hH,
    MeasureUniqueness.value_union_zero_of_em em ν hE hH h0E h0H,
    fun ω hω => ⟨hgood ω (fun h => hω (Or.inl h)),hgoodH ω (fun h => hω (Or.inr h))⟩⟩


end PHI1ACFree.CompactAnalysis
