module

public import PHI1Paper.TreeEquivariantExistence

@[expose] public section

/-! # The two-leaf base case of the actual-source classification

There are no proper nonsingleton clusters. The normalized source has one
point; its cone has least full-cell target dimension one. These are native
source statements, not deductions from a stipulated abstract fan.
-/
namespace PHI1Paper.TwoLeafSpaces

open PhiMeans.ChoiceFree PHI1ACFree
open PHI1Choice.FiniteGram
open SourceCentering GeneralTreeGram ProperTreeCoordinates TreeRayPoints
open ConeRankShift

theorem proper_cluster_size_two : ProperClusterIndex.size 2=0 := by decide

theorem no_proper_cluster_two (i : Fin (ProperClusterIndex.size 2)) : False :=
  Fin.elim0 (Fin.cast proper_cluster_size_two i)

/-- The actual two-leaf projective ultrametric space is a singleton. -/
theorem projective_two_eq_star (em : ∀ P : Prop, P ∨ ¬P)
    (x : ProjectiveTree 2) : x=star em (by decide : 2 ≤ 2) := by
  apply coordinates_injective em (by decide : 2 ≤ 2)
  exact funext (fun i => (no_proper_cluster_two i).elim)

theorem projective_two_feasible_zero (em : ∀ P : Prop, P ∨ ¬P) :
    ProjectiveFeasible em (by decide : 2 ≤ 2) 0 := by
  let v : Fin (ProperClusterIndex.size 2) → Fin 0 → CutReal := fun _ _ => 0
  have hM : CompatibleEntries (gram v) := fun i => (no_proper_cluster_two i).elim
  refine ⟨ProperTreeCoordinates.map v,?_,
    constructed_map_preserves_full_cells em (by decide : 2 ≤ 2) (gram v) hM v
      (fun _ _ => rfl),map_star em (by decide : 2 ≤ 2) v⟩
  intro x y _
  exact (projective_two_eq_star em x).trans (projective_two_eq_star em y).symm

/-- The least target dimension of the normalized two-leaf source is zero. -/
theorem projective_two_least_dimension_zero (em : ∀ P : Prop, P ∨ ¬P) :
    ProjectiveFeasible em (by decide : 2 ≤ 2) 0 ∧
      ∀ k : ℕ, k<0 → ¬ProjectiveFeasible em (by decide : 2 ≤ 2) k :=
  ⟨projective_two_feasible_zero em,fun _ hk => (Nat.not_lt_zero _ hk).elim⟩

/-- The full two-leaf cone has least target dimension one. -/
theorem cone_two_least_dimension_one (em : ∀ P : Prop, P ∨ ¬P) :
    ConeFeasible 2 1 ∧ ∀ k : ℕ, k<1 → ¬ConeFeasible 2 k :=
  (least_dimension_shift em (by decide : 2 ≤ 2)).mp (projective_two_least_dimension_zero em)

end PHI1Paper.TwoLeafSpaces
