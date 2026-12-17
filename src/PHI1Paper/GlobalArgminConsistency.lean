module

public import PHI1Paper.CompactLocalization

@[expose] public section

namespace PHI1ACFree.CompactAnalysis
open Set PhiMeans.ChoiceFree BracketedReal
set_option autoImplicit false
local notation "C" => CutReal
local notation "Q" => ConstructiveRational
local notation "q" => (ofBase : Q → C)
private local instance (priority := 2000) : IsOrderedRing Q := BracketedReal.orderedRingOfStrictLinearOrder
private local instance : IsOrderedRing C := PHI1ACFree.CutScalars.orderedRing
universe u
variable {X : Type u}

/-- Local objective convergence and eventual global empirical trapping
give set-valued global approximate-argmin consistency for a fixed loss. -/
theorem cutGlobalApproximateMin_eventually_near_argmin_of_compact_of_em
    (d : DistanceData C X) {K : Set X} {F : X → C}
    (hCompact : HasFiniteCutOpenSubcovers.{u,u} d K)
    (hMod : CutUniformScalarModulus d K F) (em : ∀ P : Prop, P ∨ ¬ P)
    (anchor : X) (hAnchor : anchor ∈ K)
    (hSublevel : ∀ x, F x ≤ F anchor → x ∈ K)
    {G : ℕ → X → C} (hu : CutUniformConvergenceOn K G F) {err : ℕ → C}
    (he : ∀ η : Q, 0 < η → ∃ N : ℕ, ∀ n ≥ N, err n ≤ q η)
    (hTrap : ∃ N : ℕ, ∀ n ≥ N, ∀ x : X,
      IsCutApproximateMinOn (G n) univ x (err n) → x ∈ K) :
    ∀ ε : Q, 0 < ε → ∃ N : ℕ, ∀ n ≥ N, ∀ x : X,
      IsCutApproximateMinOn (G n) univ x (err n) →
        ∃ z ∈ cutArgminSet F univ, d.dist x z ≤ q ε := by
  intro ε hε
  obtain ⟨N, hN⟩ := cutApproximateMinOn_eventually_near_argmin_of_compact_of_em
    d hCompact ⟨anchor, hAnchor⟩ hMod em hu he ε hε
  obtain ⟨T, hT⟩ := hTrap
  refine ⟨max N T, fun n hn x hx => ?_⟩
  have hxK := hT n ((le_max_right _ _).trans hn) x hx
  obtain ⟨z, hz, hdist⟩ := hN n ((le_max_left _ _).trans hn) x
    ⟨hxK, fun y _ => hx.2 y trivial⟩
  exact ⟨z, (isCutMinOn_univ_iff_of_sublevelTrap em anchor hAnchor hSublevel z).mpr hz, hdist⟩

/-- Uniform control of all global approximate empirical minimizers on
a specified outcome set, with the whole population argmin as target. -/
def CutGlobalApproximateMinUniformlyNearArgminOn {Ω : Type*}
    (d : DistanceData C X) (F : X → C) (G : Ω → ℕ → X → C)
    (err : ℕ → C) (outcomes : Set Ω) : Prop :=
  ∀ ε : Q, 0 < ε → ∃ N : ℕ, ∀ n ≥ N, ∀ ω ∈ outcomes, ∀ x : X,
    IsCutApproximateMinOn (G ω n) univ x (err n) →
      ∃ z ∈ cutArgminSet F univ, d.dist x z ≤ q ε

/-- A common local objective law and common trapping time give one
consistency time for all outcomes in the supplied set. The compact
population gap is derived for the fixed objective before outcomes or
empirical minimizers are introduced. -/
theorem cutGlobalApproximateMin_uniformly_near_argmin_on_outcomes_of_compact_of_em
    {Ω : Type*} (d : DistanceData C X) {K : Set X} {F : X → C}
    (hCompact : HasFiniteCutOpenSubcovers.{u,u} d K)
    (hMod : CutUniformScalarModulus d K F) (em : ∀ P : Prop, P ∨ ¬ P)
    (anchor : X) (hAnchor : anchor ∈ K)
    (hSublevel : ∀ x, F x ≤ F anchor → x ∈ K)
    {G : Ω → ℕ → X → C} {outcomes : Set Ω}
    (hu : CutUniformConvergenceOn (outcomes ×ˢ K)
      (fun n p => G p.1 n p.2) (fun p => F p.2)) {err : ℕ → C}
    (he : ∀ η : Q, 0 < η → ∃ N : ℕ, ∀ n ≥ N, err n ≤ q η)
    (hTrap : ∃ N : ℕ, ∀ n ≥ N, ∀ ω ∈ outcomes, ∀ x : X,
      IsCutApproximateMinOn (G ω n) univ x (err n) → x ∈ K) :
    CutGlobalApproximateMinUniformlyNearArgminOn d F G err outcomes := by
  obtain ⟨m, hm⟩ := exists_isCutMinOn_of_compact_of_em
    d hCompact ⟨anchor, hAnchor⟩ hMod em
  intro ε hε
  obtain ⟨δ, hδ, hCases⟩ := cutArgmin_uniform_near_or_gap_of_compact_of_em
    d hCompact hMod em hm hε
  obtain ⟨s, hs, hss⟩ := exists_rational_half hδ
  obtain ⟨η, hη, hηη⟩ := exists_rational_half hs
  have hηs : η < s := by
    rw [← hηη]
    exact _root_.lt_add_of_pos_right _ hη
  have hBudget : η + η + η < δ := calc
    _ = s + η := by rw [hηη]
    _ = η + s := _root_.add_comm _ _
    _ < s + s := by simpa only [_root_.add_comm] using _root_.add_lt_add_right hηs s
    _ = δ := hss
  obtain ⟨N, hN⟩ := hu η hη
  obtain ⟨L, hL⟩ := he η hη
  obtain ⟨T, hT⟩ := hTrap
  refine ⟨max T (max N L), fun n hn ω hω x hx => ?_⟩
  have hnT : T ≤ n := (le_max_left _ _).trans hn
  have hnN : N ≤ n := (le_max_left N L).trans ((le_max_right _ _).trans hn)
  have hnL : L ≤ n := (le_max_right N L).trans ((le_max_right _ _).trans hn)
  have hxK := hT n hnT ω hω x hx
  have hη₀ : (0 : C) ≤ q η := ofBase_le_iff.mpr hη.le
  have hNx := (cutDistanceData_dist_le_iff hη₀).mp (hN n hnN (ω, x) ⟨hω, hxK⟩)
  have hNm := (cutDistanceData_dist_le_iff hη₀).mp (hN n hnN (ω, m) ⟨hω, hm.1⟩)
  have hClose : F x ≤ F m + q (η + η + η) := calc
    _ ≤ G ω n x + q η := hNx.2
    _ ≤ (G ω n m + err n) + q η := BracketedReal.add_le_add (hx.2 m trivial) le_rfl
    _ ≤ ((F m + q η) + q η) + q η :=
      BracketedReal.add_le_add (BracketedReal.add_le_add hNm.1 (hL n hnL)) le_rfl
    _ = _ := by rw [ofBase_add, ofBase_add]; abel
  rcases hCases x hxK with ⟨z, hz, hdist⟩ | hGap
  · exact ⟨z, (isCutMinOn_univ_iff_of_sublevelTrap em anchor hAnchor hSublevel z).mpr hz, hdist⟩
  · exact False.elim ((not_le_of_gt hBudget)
      (ofBase_le_iff.mp (cut_le_of_add_left_le (hGap.trans hClose))))

/-- A common measurable null event for the local objective law and
empirical trapping is preserved by the global set-valued consistency
argument. No new event or minimizing selector is constructed. -/
theorem cutGlobalApproximateMin_almostSure_near_argmin_of_compact_of_em
    {Ω : Type*} [MeasurableSpace Ω] (ν : CutMeasure Ω)
    (d : DistanceData C X) {K : Set X} {F : X → C}
    (hCompact : HasFiniteCutOpenSubcovers.{u,u} d K)
    (hMod : CutUniformScalarModulus d K F) (em : ∀ P : Prop, P ∨ ¬ P)
    (anchor : X) (hAnchor : anchor ∈ K)
    (hSublevel : ∀ x, F x ≤ F anchor → x ∈ K)
    {G : Ω → ℕ → X → C} {err : ℕ → C}
    (he : ∀ η : Q, 0 < η → ∃ N : ℕ, ∀ n ≥ N, err n ≤ q η)
    (hCommon : ∃ (bad : Set Ω) (hbad : MeasurableSet bad), ν.value bad hbad = 0 ∧
      ∀ ω ∉ bad, CutUniformConvergenceOn K (G ω) F ∧
        ∃ N : ℕ, ∀ n ≥ N, ∀ x : X,
          IsCutApproximateMinOn (G ω n) univ x (err n) → x ∈ K) :
    ∃ (bad : Set Ω) (hbad : MeasurableSet bad), ν.value bad hbad = 0 ∧ ∀ ω ∉ bad,
      ∀ ε : Q, 0 < ε → ∃ N : ℕ, ∀ n ≥ N, ∀ x : X,
        IsCutApproximateMinOn (G ω n) univ x (err n) →
          ∃ z ∈ cutArgminSet F univ, d.dist x z ≤ q ε := by
  obtain ⟨bad, hbad, hnull, hω⟩ := hCommon
  refine ⟨bad, hbad, hnull, fun ω hgood => ?_⟩
  exact cutGlobalApproximateMin_eventually_near_argmin_of_compact_of_em
    d hCompact hMod em anchor hAnchor hSublevel (hω ω hgood).1 he (hω ω hgood).2

end PHI1ACFree.CompactAnalysis
