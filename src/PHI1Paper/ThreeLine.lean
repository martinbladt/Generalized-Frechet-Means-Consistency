module
public import PHI1Paper.FixedRank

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

include em in
theorem line_obstruction (u : Fin 3 → Coordinates 1) (nz : ∀ i, u i≠0)
    (nd : ∀ i j, i≠j → ∀ x y : C, 0<x → 0<y → x • u i ≠ y • u j) : False := by
  have z (i : Fin 3) : u i 0≠0 := by
    intro e
    apply nz i
    funext j
    rw [Fin.eq_zero j]
    exact e
  have s (i : Fin 3) := dichotomy em (z i)
  have pp {i j : Fin 3} (d : i≠j) (a : 0<u i 0) (b : 0<u j 0) : False := by
    apply nd i j d _ _ b a
    funext l
    rw [Fin.eq_zero l]
    exact mul_comm _ _
  have nn {i j : Fin 3} (d : i≠j) (a : 0< -u i 0) (b : 0< -u j 0) : False := by
    apply nd i j d _ _ b a
    funext l
    rw [Fin.eq_zero l]
    change -u j 0 * u i 0 = -u i 0 * u j 0
    ring
  rcases s 0 with a|a <;> rcases s 1 with b|b <;> rcases s 2 with c|c
  · exact pp (by decide) a b
  · exact pp (by decide) a b
  · exact pp (by decide) a c
  · exact nn (by decide) b c
  · exact pp (by decide) b c
  · exact nn (by decide) a c
  · exact nn (by decide) a b
  · exact nn (by decide) a b

include em in
theorem no_three (u : Family 3 1) (nc : NoCompatibleCollisions (gram u)) : False := by
  apply line_obstruction em (fun i => u (TreeThreeLeafSource.index i)) (fun _ => ray_ne_zero u nc _)
  intro i j h x y hx hy
  exact pos_distinct nc (fun e => h (congrArg TreeThreeLeafSource.position e)) hx hy

end PHI1Paper.LinkParity
