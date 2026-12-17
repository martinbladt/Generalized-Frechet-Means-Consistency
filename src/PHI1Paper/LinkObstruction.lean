module
public import PHI1Paper.LinkNodes
public import PHI1Paper.LinkCancel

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
theorem no_four (v : Family 4 3) (h : NoCompatibleCollisions (gram v)) : False :=
  no_drawing (drawing_four v h) em

include em in
theorem no_FourGram3 : ¬FourGram3 := by
  rintro ⟨M,p,r,_,h⟩
  obtain ⟨v,hv⟩ := exists_factor_of_rank_bound em M p r
  have e : gram v = M := funext fun i => funext (hv i)
  rw [←e] at h
  exact no_four em v h

include em in
/-- Article, local dimension obstruction. -/
theorem local_dimension :
    ∀ m r : ℕ, 4 ≤ m → (Realizable m r → m ≤ r) ∧ (ConeRealizable m r → m+1 ≤ r) :=
  (local_dimension_iff em).mpr (no_FourGram3 em)

end PHI1Paper.LinkParity
