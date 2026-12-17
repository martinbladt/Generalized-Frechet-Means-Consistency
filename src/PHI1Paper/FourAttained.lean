module
public import PHI1Paper.FourLabels
public import PHI1Paper.ExactTrivial
public import PHI1Paper.ExactHalf
public import PHI1Paper.ExactThird
public import PHI1Paper.ExactQuarter

@[expose] public section
namespace PHI1Paper.Quartic
open PhiMeans.ChoiceFree PHI1ACFree CompactAnalysis
open PHI1Choice.FiniteGram PHI1Equivariance.PermutationRepresentation PSDGram
open ProperTreeCoordinates GeneralTreeGram SharpGramFactor FiniteOrthogonalCongruence
open MaskAlgebra ClusterHeights BranchRestriction LinkParity NormalizedCompletion
set_option autoImplicit false
set_option maxRecDepth 6000
set_option maxHeartbeats 3000000
local instance : IsOrderedRing CutReal := CutScalars.orderedRing
local notation "C" => CutReal
variable (em : ∀ P : Prop, P ∨ ¬P)
open TreeEquivariantExistence TreeExactGroupRealization TreeGramStabilizers ProperTreeSymmetry
open FinitePartialPermutation
attribute [local instance 3000] branchGroup
attribute [local instance 4000] allDec exDec
local notation "hn" => (by decide : 2≤4)

variable (G : Subgroup (P 4))
include em in
theorem trivial_occurs : Found unit4 := Trivial.occurrence em
include em in
theorem double_occurs (i : Fin 3) : Found (half4 i) :=
  shift_found (Half.occurrence em) (move_double i)
include em in
theorem third_occurs (i : Fin 4) : Found (third4 i) :=
  shift_found (Third.occurrence em) (move_third i)
include em in
theorem quarter_occurs (i : Fin 3) : Found (quarter4 i) :=
  shift_found (Quarter.occurrence em) (move_quarter i)

theorem attained (c : Candidate G) : ExactProjectiveRealization em hn G 4 := by
  rcases c with h|⟨i,h⟩|⟨i,h⟩|⟨i,h⟩
  · exact exact_of_found em (trivial_occurs em) G (fun s => (h s).trans (unit_iff s).symm)
  · exact exact_of_found em (double_occurs em i) G (fun s => (h s).trans (half_iff s i).symm)
  · exact exact_of_found em (third_occurs em i) G (fun s => (h s).trans (third_iff s i).symm)
  · exact exact_of_found em (quarter_occurs em i) G (fun s => (h s).trans (quarter_iff s i).symm)

/-- The ten nontrivial labelled groups together with the trivial group. -/
theorem frontier_iff :
    (ExactProjectiveRealization em hn G 4 ↔ Candidate G) ∧
    (ExactConeRealization em hn G 5 ↔ Candidate G) := by
  have h : ExactProjectiveRealization em hn G 4 ↔ Candidate G :=
    ⟨fun f => exact_frontier_necessary em G (.inl f),attained em G⟩
  exact ⟨h,(exact_shift em G 4).trans h⟩

theorem prescribed_four (r : ℕ) :
    (ProjectiveGroupFeasible em hn G r ↔ (Candidate G ∧ 4≤r) ∨ 5≤r) ∧
    (ConeGroupFeasible em hn G r ↔ (Candidate G ∧ 5≤r) ∨ 6≤r) := by
  rcases em (Candidate G) with c|c
  · have e (u : ℕ) : ProjectiveGroupFeasible em hn G u ↔ 4≤u := by
      constructor
      · rintro ⟨_,f,hi,hf,_⟩
        exact (local_dimension em 4 u (by decide)).1 ⟨f,hi,hf⟩
      · intro l
        rcases Nat.eq_or_lt_of_le l with rfl|h
        · obtain ⟨M,m,_⟩ := attained em G c
          exact ⟨M,m⟩
        exact four_upper em G u h
    constructor
    · rw [e];exact ⟨fun l => .inl ⟨c,l⟩,fun h => h.elim And.right (fun t => by omega)⟩
    · cases r with
      | zero => exact ⟨fun h => (no_zero_dimensional_group_cone em _ _ h).elim,
          fun h => (h.elim (fun k => Nat.not_succ_le_zero 4 k.2) (Nat.not_succ_le_zero 5)).elim⟩
      | succ r =>
        rw [group_feasibility_shift em hn G,e]
        exact ⟨fun l => .inl ⟨c,Nat.succ_le_succ l⟩,
          fun h => h.elim (fun t => Nat.le_of_succ_le_succ t.2) (fun t => by omega)⟩
  · have x := outside_frontier em G r c
    simp only [c,false_and,false_or]
    exact x

include em in
theorem minimum_four (r : ℕ) :
    (Realizable 4 r ↔ 4≤r) ∧ (ConeRealizable 4 r ↔ 5≤r) := by
  have c : Candidate (trivialLeaves 4) :=
    Or.inl (fun s => ⟨fun h => trivial_eq ⟨s,h⟩,fun h => h.symm ▸ (trivialLeaves 4).one_mem⟩)
  have u := prescribed_four em (trivialLeaves 4) r
  rw [free_projective em hn,free_cone em hn,u.1,u.2]
  exact ⟨⟨fun h => h.elim And.right (fun t => by omega),fun t => .inl ⟨c,t⟩⟩,
         ⟨fun h => h.elim And.right (fun t => by omega),fun t => .inl ⟨c,t⟩⟩⟩

end PHI1Paper.Quartic
