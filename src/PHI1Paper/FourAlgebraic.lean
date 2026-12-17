module
public import PHI1Paper.FourComplete
public import PHI1Paper.AlgebraicLift
public import PHI1Paper.FourAlgebraicFactor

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

open AlgebraicSelection UniformAlgebraicTrees
variable (G : Subgroup (P 4))
include em in
theorem small_algebraic (c : Candidate G) : Available G 4 := by
  rcases c with h|⟨i,h⟩|⟨i,h⟩|⟨i,h⟩
  · exact select_alg (algebraic_found em _ Trivial.inputs (Trivial.valid em) _ Trivial.symmetry)
      G (fun s => (h s).trans (unit_iff s).symm)
  · have v := algebraic_found em _ Half.inputs (Half.valid em) _ Half.symmetry
    exact select_alg (move_alg v (move_double i)) G (fun s => (h s).trans (half_iff s i).symm)
  · have v := algebraic_found em _ Third.inputs (Third.valid em) _ Third.symmetry
    exact select_alg (move_alg v (move_third i)) G (fun s => (h s).trans (third_iff s i).symm)
  · have v := algebraic_found em _ Quarter.inputs (Quarter.valid em) _ Quarter.symmetry
    exact select_alg (move_alg v (move_quarter i)) G (fun s => (h s).trans (quarter_iff s i).symm)

include em in
theorem algebraic_all_lifts (c : Candidate G) (r : ℕ) (l : 4≤r) :
    Available G r ∧ ConeAvailable hn G (r+1) :=
  let h := increase (small_algebraic em G c) l
  ⟨h,push_cone h hn⟩

include em in
theorem algebraic_frontier : (Available G 4 ↔ Candidate G) ∧
    (ConeAvailable hn G 5 ↔ Candidate G) := by
  constructor
  · refine ⟨?_,small_algebraic em G⟩
    rintro ⟨v,_,a⟩
    exact (frontier_iff em G).1.mp ((projective_system em hn G).mpr ⟨v,a⟩)
  · refine ⟨?_,fun c => push_cone (small_algebraic em G c) hn⟩
    rintro ⟨v,_,a⟩
    exact (frontier_iff em G).2.mp ((cone_system em hn G).mpr ⟨v,a⟩)
end PHI1Paper.Quartic
