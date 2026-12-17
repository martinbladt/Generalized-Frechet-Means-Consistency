module
public import PHI1Paper.RationalSystems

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

open AlgebraicSelection UniformAlgebraicTrees
attribute [local instance 3000] branchGroup
variable {n q : ℕ} {G : Subgroup (P n)}
theorem alg0 : Algebraic 0 :=
  quadratic_root (by rw [zero_mul];exact rat_zero)

def front (a : C) (x : Coordinates q) : Coordinates (q+1) := Fin.cases a x

theorem alg_front {a : C} {x : Coordinates q} (ha : Algebraic a) (hx : All Algebraic x) :
    All Algebraic (front a x) := by
  intro i
  refine Fin.cases ?_ (fun k => ?_) i
  · exact ha
  · exact hx k

theorem push_alg {v : Family n q} (h : Valid G v) : Valid G (fun i => front 0 (v i)) := by
  have e : gram (fun i => front 0 (v i))=gram v := by
    funext i j
    change (0:C)*0+gram v i j=_
    rw [zero_mul,zero_add]
  unfold Valid
  rw [e]
  exact h

theorem increase {r : ℕ} (h : Available G q) (l : q≤r) : Available G r := by
  induction l with
  | refl => exact h
  | step _ ih =>
    obtain ⟨v,a,c⟩ := ih
    exact ⟨fun i => front 0 (v i),fun i => alg_front alg0 (a i),push_alg c⟩

theorem push_cone (h : Available G q) (hn : 2≤n) : ConeAvailable hn G (q+1) := by
  obtain ⟨v,a,c⟩ := h
  obtain ⟨s,_,e⟩ := CutRoots.nonnegative_square_root _
    (natInverse_positive (Nat.choose_pos hn)).le
  have sa : Algebraic s := quadratic_root (by rw [e];exact RationalSystems.rational_inverse _)
  let z : Fin (ProperClusterIndex.size n+1) → Coordinates (q+1) :=
    Fin.cases (front s 0) (fun i => front 0 (v i))
  refine ⟨z,?_,⟨?_,?_⟩,push_alg c⟩
  · intro i
    refine Fin.cases ?_ (fun k => ?_) i
    · exact alg_front sa (fun _ => alg0)
    · exact alg_front alg0 (a k)
  · change s*s+dot (0 : Coordinates q) 0=_
    rw [dot_zero_left,add_zero,e]
  · intro i
    change s*0+dot (0 : Coordinates q) (v i)=0
    rw [mul_zero,dot_zero_left,add_zero]
end PHI1Paper.Quartic
