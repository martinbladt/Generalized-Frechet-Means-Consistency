module
public import PHI1Paper.UniformAlgebraicTrees
public import PHI1Paper.RationalTreeCompletion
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

open AlgebraicSelection BracketedReal NormalizedCompletion
local notation "Q" => ConstructiveRational
local instance (priority := 2500) : IsOrderedRing Q := explicitOrderedRing
local instance (priority := 2500) : Nontrivial Q :=
  (inferInstance : IsStrictOrderedRing Q).toNontrivial
local instance (priority := 2500) : Inv Q :=
  (inferInstance : Field Q).toDivisionRing.toDivInvMonoid.toInv

def RatCut (x : C) := ∃ r : Q, x=ofBase r
def RatGram {m : ℕ} (M : Fin m → Fin m → C) := ∀ i j, RatCut (M i j)
theorem rat_zero : RatCut 0 := ⟨0,rfl⟩

theorem RatCut.add {x y : C} (a : RatCut x) (b : RatCut y) : RatCut (x+y) := by
  obtain ⟨s,rfl⟩ := a
  obtain ⟨t,rfl⟩ := b
  exact ⟨s+t,(ofBase_add _ _).symm⟩
theorem RatCut.mul {x y : C} (a : RatCut x) (b : RatCut y) : RatCut (x*y) := by
  obtain ⟨s,rfl⟩ := a
  obtain ⟨t,rfl⟩ := b
  exact ⟨s*t,(ofBase_mul _ _).symm⟩
theorem RatCut.sub {x y : C} (a : RatCut x) (b : RatCut y) : RatCut (x-y) := by
  obtain ⟨s,rfl⟩ := a
  obtain ⟨t,rfl⟩ := b
  refine ⟨s-t,?_⟩
  rw [sub_eq_add_neg,sub_eq_add_neg,ofBase_add,ofBase_neg]

theorem RatCut.inv {x t : C} (a : RatCut x) (e : t*x=1) : RatCut t := by
  obtain ⟨s,rfl⟩ := a
  have n : s≠0 := by
    intro h
    rw [h] at e
    change t*0=1 at e
    rw [mul_zero] at e
    exact CutAtomCompletion.one_positive.ne e
  have h : ofBase s * ofBase s⁻¹ = (1 : C) := by
    rw [←ofBase_mul,mul_inv_cancel₀ n];rfl
  exact ⟨s⁻¹,by calc
    t = t * (ofBase s * ofBase s⁻¹) := by rw [h,mul_one]
    _ = _ := by rw [←mul_assoc,e,one_mul]⟩

theorem fraction_clear (a : Q) :
    ∃ d u v : ℕ, 0<d ∧ (d : Q)*a=(u : Q)-(v : Q) := by
  refine Quotient.inductionOn a ?_
  intro x
  let d := x.den.toNat
  let u := x.num.toNat
  let v := (-x.num).toNat
  have hd : (d : Int) = x.den := Int.toNat_of_nonneg x.den_pos.le
  have hx : (u : Int) - (v : Int) = x.num := by unfold u v;omega
  refine ⟨d,u,v,by have := x.den_pos;omega,?_⟩
  rw [sub_eq_add_neg,ConstructiveRational.natCast_eq_mk,ConstructiveRational.natCast_eq_mk,
    ConstructiveRational.natCast_eq_mk]
  apply Quotient.sound
  change ((d : Int) * x.num) * (1*1)=((u : Int)*1 + (-(v : Int))*1) * (1*x.den)
  rw [hd,Int.mul_one,Int.mul_one,Int.mul_one,Int.mul_one,Int.one_mul,←sub_eq_add_neg,hx,Int.mul_comm]

theorem quadratic_root {x : C} (h : RatCut (x*x)) : Algebraic x := by
  obtain ⟨a,ha⟩ := h
  obtain ⟨d,u,v,hd,e⟩ := fraction_clear a
  have z : (d : C) * (x*x) = (u : C) - (v : C) := by
    rw [ha,←ofBase_natCast,←ofBase_mul,e,sub_eq_add_neg,ofBase_add,ofBase_neg,
      ofBase_natCast,ofBase_natCast,sub_eq_add_neg]
  have pos : (d : C)≠0 := by
    intro he
    have eq := natInverse_cancel hd
    rw [he,zero_mul] at eq
    exact CutAtomCompletion.one_positive.ne eq
  refine ⟨[(d,0),(v,u),(0,0)],?_,?_⟩
  · simpa only [coeff,Nat.cast_zero,sub_zero] using pos
  · simp only [List.map_cons,List.map_nil,horner,coeff,Nat.cast_zero,sub_zero]
    calc
      _ = ((d : C)*(x*x)) - ((u : C)-(v : C)) := by ring
      _ = 0 := sub_eq_zero.mpr z

end PHI1Paper.LinkParity
