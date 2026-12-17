module
public import PHI1Paper.FourAlternatives
public import PHI1Paper.SwapObstruction

@[expose] public section
namespace PHI1Paper.LinkParity
open PhiMeans.ChoiceFree PHI1ACFree CompactAnalysis
open PHI1Choice.FiniteGram PHI1Equivariance.PermutationRepresentation PSDGram
open ProperTreeCoordinates GeneralTreeGram SharpGramFactor FiniteOrthogonalCongruence
open MaskAlgebra ClusterHeights BranchRestriction
set_option autoImplicit false
local instance : IsOrderedRing CutReal := CutScalars.orderedRing
local notation "C" => CutReal
variable (em : ∀ P : Prop, P ∨ ¬P)

open TreeEquivariantExistence TreeExactGroupRealization TreeFullSymmetry FinitePartialPermutation
attribute [local instance 3000] branchGroup
variable (G : Subgroup (P 4)) (r : ℕ)
local notation "hn" => (by decide : 2≤4)

include em in
theorem forbidden_lower (bad : Forbidden G) (f : ProjectiveGroupFeasible em hn G r) : 5≤r := by
  rcases bad with ⟨a,b,ne,h⟩|h
  · obtain ⟨M,hM⟩ := f
    obtain ⟨p,t,c,n,s⟩ := (projective_equivariant_realization_iff em _ _ _).mp hM
    have e : SwapGram a b r := ⟨M,p,t,c,n,s ⟨_,h⟩⟩
    have g := (swapGram_iff em hn a b ne).mp e
    exact (transposition_dimension em 4 r (by decide) a b ne).1 g
  · exact klein_lower em G h r f

include em in
theorem four_upper (h : 5≤r) : ProjectiveGroupFeasible em hn G r := by
  obtain ⟨M,hM⟩ := (projective_fully_symmetric_feasible_iff em hn (q:=r)).mpr
    (Nat.le_trans (by decide : Nat.choose 4 2-1≤5) h)
  obtain ⟨p,t,c,n,s⟩ := (projective_equivariant_realization_iff em _ _ _).mp hM
  exact ⟨M,(projective_equivariant_realization_iff em _ _ _).mpr
    ⟨p,t,c,n,fun x => s ⟨x.val,True.intro⟩⟩⟩

include em in
/-- Every group outside the four candidate types has sharp prescribed
thresholds five and six, for the actual projective and cone maps. -/
theorem outside_frontier (out : ¬Candidate G) :
    (ProjectiveGroupFeasible em hn G r ↔ 5≤r) ∧ (ConeGroupFeasible em hn G r ↔ 6≤r) := by
  have bad : Forbidden G := by
    rcases em (Forbidden G) with b|b
    · exact b
    exact (out (candidates_of_no_obstruction em b)).elim
  constructor
  · exact ⟨forbidden_lower em G r bad,four_upper em G r⟩
  cases r with
  | zero => exact ⟨fun h => (no_zero_dimensional_group_cone em _ _ h).elim,
                   fun h => (Nat.not_succ_le_zero 5 h).elim⟩
  | succ d =>
    rw [group_feasibility_shift em hn G]
    exact ⟨fun h => Nat.succ_le_succ (forbidden_lower em G d bad h),
      fun h => four_upper em G d (Nat.le_of_succ_le_succ h)⟩

include em in
theorem exact_shift :
    ExactConeRealization em hn G (r+1) ↔ ExactProjectiveRealization em hn G r := by
  constructor
  · rintro ⟨M,h,e⟩
    exact ⟨M,(prescribed_group_dimension_shift em hn G M).mp h,e⟩
  · rintro ⟨M,h,e⟩
    exact ⟨M,(prescribed_group_dimension_shift em hn G M).mpr h,e⟩

include em in
theorem frontier_necessary (f : ProjectiveGroupFeasible em hn G 4) : Candidate G := by
  apply candidates_of_no_obstruction em
  intro bad
  exact (by decide : ¬5≤4) (forbidden_lower em G 4 bad f)

include em in
theorem exact_frontier_necessary (f : ExactProjectiveRealization em hn G 4 ∨
    ExactConeRealization em hn G 5) : Candidate G := by
  rw [exact_shift em G 4] at f
  obtain ⟨M,h,_⟩ := f.elim id id
  exact frontier_necessary em G ⟨M,h⟩

end PHI1Paper.LinkParity
