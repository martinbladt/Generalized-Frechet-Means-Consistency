module

public import PHI1ACFree.CompactArgminCompactness

@[expose] public section

namespace PHI1ACFree.CompactAnalysis

open Set PhiMeans.ChoiceFree BracketedReal
set_option autoImplicit false
universe u
variable {X : Type u}
local notation "C" => CutReal

/-- Trapping the population sublevel at an anchor identifies minima on
the candidate set with global minima. No compactness or attainment is
asserted by this elementary implication. -/
theorem isCutMinOn_univ_iff_of_sublevelTrap {K : Set X} {F : X → C}
    (em : ∀ P : Prop, P ∨ ¬ P) (anchor : X) (hAnchor : anchor ∈ K)
    (hSublevel : ∀ x, F x ≤ F anchor → x ∈ K) (x : X) :
    IsCutMinOn F univ x ↔ IsCutMinOn F K x := by
  constructor
  · intro hx
    exact ⟨hSublevel x (hx.2 anchor trivial), fun y _ => hx.2 y trivial⟩
  · intro hx
    refine ⟨trivial, fun y _ => ?_⟩
    rcases em (y ∈ K) with hy | hy
    · exact hx.2 y hy
    · have hNot : ¬ F y ≤ F anchor := fun h => hy (hSublevel y h)
      exact (hx.2 anchor hAnchor).trans
        ((cut_le_total_of_em em (F anchor) (F y)).resolve_right hNot)

/-- The entire global argmin set equals the argmin set on the trapped
population sublevel domain. The equality includes every minimizer. -/
theorem cutArgminSet_univ_eq_of_sublevelTrap {K : Set X} {F : X → C}
    (em : ∀ P : Prop, P ∨ ¬ P) (anchor : X) (hAnchor : anchor ∈ K)
    (hSublevel : ∀ x, F x ≤ F anchor → x ∈ K) :
    cutArgminSet F univ = cutArgminSet F K :=
  Set.ext (fun x => isCutMinOn_univ_iff_of_sublevelTrap em anchor hAnchor hSublevel x)

/-- Compact attainment on the trapped sublevel domain supplies an
actual global minimum. The witness is eliminated only inside `Prop`. -/
theorem exists_isCutMinOn_univ_of_compact_sublevelTrap_of_em
    (d : DistanceData C X) {K : Set X} {F : X → C}
    (hCompact : HasFiniteCutOpenSubcovers.{u,u} d K)
    (hMod : CutUniformScalarModulus d K F) (em : ∀ P : Prop, P ∨ ¬ P)
    (anchor : X) (hAnchor : anchor ∈ K)
    (hSublevel : ∀ x, F x ≤ F anchor → x ∈ K) :
    ∃ m, IsCutMinOn F univ m := by
  obtain ⟨m, hm⟩ := exists_isCutMinOn_of_compact_of_em
    d hCompact ⟨anchor, hAnchor⟩ hMod em
  exact ⟨m, (isCutMinOn_univ_iff_of_sublevelTrap em anchor hAnchor hSublevel m).mpr hm⟩

/-- Once a compact anchor sublevel trap is established, the global
minimizer set is nonempty and compact. -/
theorem cutArgminSet_univ_nonempty_compact_of_sublevelTrap_of_em
    (d : DistanceData C X) {K : Set X} {F : X → C}
    (hCompact : HasFiniteCutOpenSubcovers.{u,u} d K)
    (hMod : CutUniformScalarModulus d K F) (em : ∀ P : Prop, P ∨ ¬ P)
    (anchor : X) (hAnchor : anchor ∈ K)
    (hTrap : ∀ x, F x ≤ F anchor → x ∈ K) :
    (cutArgminSet F univ).Nonempty ∧
      HasFiniteCutOpenSubcovers.{u,u} d (cutArgminSet F univ) := by
  rw [cutArgminSet_univ_eq_of_sublevelTrap em anchor hAnchor hTrap]
  exact ⟨cutArgminSet_nonempty_of_compact_of_em d hCompact ⟨anchor, hAnchor⟩ hMod em,
    cutArgminSet_compact_of_compact_of_em d hCompact ⟨anchor, hAnchor⟩ hMod em⟩

end PHI1ACFree.CompactAnalysis
