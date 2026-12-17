module
public import PHI1Paper.LinkHeight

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

open CanonicalAmbientAction
variable {n q : ℕ}

def pair (i j : Idx n) (x y : C) : Idx n → C := x • unitCoefficient i + y • unitCoefficient j

theorem pair_sum (v : Family n q) (i j : Idx n) (x y : C) :
    combine v (pair i j x y) = x • v i + y • v j := by
  rw [pair,combine_add_coefficients,combine_smul_coefficients,combine_smul_coefficients,
    combine_unit,combine_unit]

theorem pair_first {i j : Idx n} (h : i≠j) (x y : C) : pair i j x y i=x := by
  change x*(if i=i then 1 else 0)+y*(if i=j then 1 else 0)=x
  rw [if_pos rfl,if_neg h,mul_one,mul_zero,add_zero]
theorem pair_other {i j l : Idx n} (h : l≠i) (g : l≠j) (x y : C) : pair i j x y l=0 := by
  change x*(if l=i then 1 else 0)+y*(if l=j then 1 else 0)=0
  rw [if_neg h,if_neg g,mul_zero,mul_zero,zero_add]
theorem pair_flip (i j : Idx n) (x y : C) : pair i j x y=pair j i y x := add_comm _ _

theorem pair_adm {i j : Idx n} (h : Compat (cluster i) (cluster j))
    {x y : C} (hx : 0≤x) (hy : 0≤y) : Admissible (pair i j x y) := by
  have mem (l : Idx n) (hl : pair i j x y l≠0) : l=i ∨ l=j := by
    by_cases a : l=i
    · exact Or.inl a
    by_cases b : l=j
    · exact Or.inr b
    exact (hl (pair_other a b _ _)).elim
  constructor
  · intro l
    exact add_nonneg (mul_nonneg hx ((TreeRayPoints.unit_admissible i).1 l))
      (mul_nonneg hy ((TreeRayPoints.unit_admissible j).1 l))
  · intro l m hl hm
    rcases mem l hl with rfl|rfl <;> rcases mem m hm with rfl|rfl
    · exact .inr (.inl (below_refl _))
    · exact h
    · exact TreeFreePairClosure.compat_symmetric h
    · exact .inr (.inl (below_refl _))

theorem nc_eq {v : Family n q} (h : NoCompatibleCollisions (gram v)) {a b : Idx n → C}
    (ha : Admissible a) (hb : Admissible b) (e : combine v a=combine v b) : a=b :=
  h a b ha hb ((CutEuclideanGram.coordinate_collision_iff _ v (fun _ _ => rfl) _ _).mp e)

theorem scaled_adm (i : Idx n) {x : C} (hx : 0≤x) :
    Admissible (x • unitCoefficient i) := by
  have h := pair_adm (i:=i) (j:=i) (.inr (.inl (below_refl _))) hx (le_refl (0 : C))
  rw [pair,zero_act,add_zero] at h
  exact h

theorem pos_distinct {v : Family n q} (h : NoCompatibleCollisions (gram v))
    {i j : Idx n} (ne : i≠j) {x y : C} (hx : 0<x) (hy : 0<y) : x • v i ≠ y • v j := by
  intro he
  have g := congrFun (nc_eq h (scaled_adm i hx.le) (scaled_adm j hy.le) (by
    rw [combine_smul_coefficients,combine_smul_coefficients,combine_unit,combine_unit,he])) i
  change x*(if i=i then 1 else 0) = y*(if i=j then 1 else 0) at g
  rw [if_pos rfl,if_neg ne,mul_one,mul_zero] at g
  exact hx.ne' g

theorem no_vanish {v : Family n q} (h : NoCompatibleCollisions (gram v)) {i j : Idx n}
    (ne : i≠j) (c : Compat (cluster i) (cluster j)) {x y : C} (hx : 0<x) (hy : 0≤y) :
    x • v i + y • v j ≠ 0 := by
  intro e
  have he := congrFun (nc_eq h (pair_adm c hx.le hy) (TreeRayPoints.zero_admissible n)
    (by rw [pair_sum,e,combine_zero])) i
  rw [pair_first ne] at he
  exact hx.ne' he

theorem produce (v : Family n 3) (h : NoCompatibleCollisions (gram v)) (f : V → Idx n)
    (hf : Function.Injective f)
    (hc : ∀ i j, Edge i j → Compat (cluster (f i)) (cluster (f j))) :
    Drawing (fun i => v (f i)) := by
  have ne {i j : V} (g : i≠j) : f i≠f j := fun e => g (hf e)
  refine ⟨fun i => ray_ne_zero v h _,fun i j e _ _ x y => pos_distinct h (ne e) x y,
    fun i j e _ _ x y => no_vanish h (ne (edge_ne i j e)) (hc i j e) x y.le,?_⟩
  intro i j k l ij kl ik il jk jl x y u w hx hy hu hw hp he
  have eq := nc_eq h (pair_adm (hc _ _ ij) hx hy) (pair_adm (hc _ _ kl) hu hw)
    (by rw [pair_sum,pair_sum];exact he)
  have a := congrFun eq (f i)
  have b := congrFun eq (f j)
  rw [pair_first (ne (edge_ne _ _ ij)),pair_other (ne ik) (ne il)] at a
  rw [pair_flip,pair_first (ne (edge_ne _ _ ij).symm),pair_other (ne jk) (ne jl)] at b
  rw [a,b,zero_add] at hp
  exact lt_irrefl _ hp

end PHI1Paper.LinkParity
