module
public import PHI1Paper.SwapPath
public import PHI1Paper.LinkObstruction
public import PHI1Paper.ThreeLine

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

open TreeEquivariantExistence
attribute [local instance 3000] branchGroup

include em in
theorem swap_impossible {m d : ℕ} (hm : 2≤m+1) (path : Nonempty (Chain (exchange m)))
    (no : ∀ u : Family (m+1) d, NoCompatibleCollisions (gram u) → False) :
    ¬SwapGram (0 : Fin (m+2)) 1 (d+3) := by
  rintro ⟨M,p,r,_,h,g⟩
  obtain ⟨v,hv⟩ := exists_factor_of_rank_bound em M p r
  have e : gram v = M := funext fun i => funext (hv i)
  rw [←e] at h g
  obtain ⟨F⟩ := path
  obtain ⟨a,b⟩ := cherry_fixed hm
  obtain ⟨u,hu⟩ := compress_fixed em _ v h g F (cherry hm) a b
  exact no u hu

include em in
theorem swap_four : ¬SwapGram (0 : Fin 4) 1 4 :=
  swap_impossible em (m:=2) (d:=1) (by decide) path4 (no_three em)

include em in
theorem swap_five : ¬SwapGram (0 : Fin 5) 1 6 :=
  swap_impossible em (m:=3) (d:=3) (by decide) path5 (no_four em)

include em in
/-- Article, transposition obstruction in both normalizations. -/
theorem transposition_dimension :
    ∀ m r : ℕ, ∀ h : 4≤m, ∀ a b : Fin m, a≠b →
      (ProjectiveGroupFeasible em (by omega : 2≤m) (singleSwap a b) r → swapThreshold m ≤ r) ∧
      (ConeGroupFeasible em (by omega : 2≤m) (singleSwap a b) r → swapThreshold m+1 ≤ r) :=
  (transposition_dimension_iff em).mpr ⟨swap_four em,swap_five em⟩

end PHI1Paper.LinkParity
