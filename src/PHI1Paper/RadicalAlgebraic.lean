module
public import PHI1Paper.FourTestData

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

open AlgebraicSelection
def pairZ (a : Int) : Z := (a.toNat,(-a).toNat)
theorem eval_pairZ (a : Int) : coeff (pairZ a) = a := by
  have h : (a.toNat:Int)-((-a).toNat:Int)=a := by omega
  unfold coeff pairZ
  have t := congrArg (fun i : Int => (i:C)) h
  simpa only [Int.cast_sub,Int.cast_natCast] using t

/-- Eliminate a quadratic radical after a quadratic substitution in x². -/
theorem norm_root (x : C) (a b g d k r : Int) (an : 0<a)
    (h : ((a:C)*(x*x)*(x*x)+b*(x*x)+g)^2 - (r:C)*((d:C)*(x*x)+k)^2=0) :
    Algebraic x := by
  refine ⟨[pairZ (a*a),pairZ (g*g-r*k*k),pairZ 0,pairZ (2*b*g-2*r*d*k),pairZ 0,
    pairZ (b*b+2*a*g-r*d*d),pairZ 0,pairZ (2*a*b),pairZ 0],?_,?_⟩
  · rw [eval_pairZ]
    exact (castPos (Int.mul_pos an an)).ne'
  · simp only [List.map_cons,List.map_nil,horner,eval_pairZ,Int.cast_zero,Int.cast_mul,
      Int.cast_sub,Int.cast_add,Int.cast_ofNat]
    calc
      _ = ((a:C)*(x*x)*(x*x)+b*(x*x)+g)^2 - (r:C)*((d:C)*(x*x)+k)^2 := by ring
      _ = _ := h

theorem norm_eq (u y : C) (a b e f : Int) (h : y*y-2*y*((a:C)+u*b)+((e:C)+u*f)=0)
    (r : Int) (hu : u*u=r) :
    (y*y-2*(a:C)*y+e)^2 - (r:C)*((-2:C)*b*y+f)^2=0 := by
  rw [←hu]
  calc
    _ = (y*y-2*y*((a:C)+u*b)+((e:C)+u*f)) *
        (y*y-2*(a:C)*y+e-u*((-2:C)*b*y+f)) := by ring
    _ = _ := by rw [h,zero_mul]

theorem from_radicals {t : Tower} (z : Roots t) (D : ℕ) (hd : 0<D) (x : C) (p : A)
    (eq : (D:C)*(x*x)=ev z p) : Algebraic x := by
  let y := (D:C)*(x*x)
  let q := sub (mul t.d p.1 p.1) (mul t.d t.e (mul t.d p.2 p.2))
  have h : y*y-2*y*val z.x p.1+val z.x q=0 := by
    unfold q y
    rw [eq,vs,vm z,vm z,vm z,←z.yy]
    unfold ev
    ring
  have e := norm_eq z.x y p.1.1 p.1.2 q.1 q.2 h t.d z.xx
  refine norm_root x ((D:Int)*D) (-2*p.1.1*D) q.1 (-2*p.1.2*D) q.2 t.d
    (Int.mul_pos (by omega) (by omega)) ?_
  simp only [Int.cast_mul,Int.cast_natCast,Int.cast_neg,Int.cast_ofNat]
  calc
    _ = (y*y-2*(p.1.1:C)*y+q.1)^2 - (t.d:C)*((-2:C)*p.1.2*y+q.2)^2 := by
      unfold y
      ring
    _ = 0 := e

end PHI1Paper.Quartic
