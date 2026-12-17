module
public import PHI1Paper.CyclicLift
public import PHI1Paper.FiveStabilizer

@[expose] public section
namespace PHI1Paper.CyclicEight
open PhiMeans.ChoiceFree PHI1ACFree
open PHI1Choice.FiniteGram PSDGram SourceCentering NormalizedCompletion
open ProperTreeCoordinates TreeRayPoints GeneralTreeGram ProjectiveGramClassification
open FourLink Shape MaskAlgebra ClusterHeights
set_option autoImplicit false
set_option maxHeartbeats 4200000
set_option maxRecDepth 9000
private local instance : IsOrderedRing CutReal := CutScalars.orderedRing
local notation "C" => CutReal
local notation "F" => (Fin 3 → CutReal)
local notation "four" => (by decide : 2≤4)
local notation "V" => Fin 10
local notation "M" => Fin 11
attribute [local instance 4000] smallAll smallSome
variable (em : ∀ P : Prop, P ∨ ¬P)

/-- After scaling by 5√6 and multiplying both second coordinates by √3,
b and z are the second and third coordinates of B, w and t those of C. -/
structure System (b z w t : C) : Prop where
  sphereB : 4*b^2+6*b*z+6*b+6*z^2+6*z-12=0
  sphereC : 4*w^2+15*t^2-30*t-225=0
  edgeB : 2*w*b-3*t*b+3*t*z-3*t+15*b+15*z-15=0
  edgeR : 4*w*b+6*w*z+6*w+6*t*b+15*t*z+3*t-30*b-15*z-75=0

theorem clear {m : ℕ} (p : 0<m) {x : C} (h : (m:C)*x=0) : x=0 :=
  nat_left_cancel p (h.trans (mul_zero _).symm)

include em in
theorem split_zero {x y : C} (e : x*y=0) : x=0 ∨ y=0 := by
  rcases em (x=0) with h|h
  · exact .inl h
  obtain ⟨z,k⟩ := SharpGramFactor.cut_inverse_witness em _ h
  exact .inr (by rw [←one_mul y,←k,mul_assoc,e,mul_zero])

include em in
theorem two_square {x y : C} (e : x^2=y^2) : x=y ∨ x= -y := by
  have p := split_zero em (x:=x-y) (y:=x- -y)
    (calc _ = x^2-y^2 := by ring
          _ = 0 := sub_eq_zero.mpr e)
  exact p.imp sub_eq_zero.mp sub_eq_zero.mp

variable {b z w t : C}

theorem System.joint (h : System b z w t) : -2*t^2+5*t*z+5*t=0 := by
  apply clear (by decide : 0<864)
  rw [Nat.cast_ofNat]
  calc
    _ = (-12*w^2+63*t^2-270*t-225)*(4*b^2+6*b*z+6*b+6*z^2+6*z-12)+
        (-18*z-54)*(4*w^2+15*t^2-30*t-225)+
        (40*w*b+36*w*z+36*w+84*t*b+114*t*z+66*t-180*b+30*z-210)*
          (2*w*b-3*t*b+3*t*z-3*t+15*b+15*z-15)+
        (-8*w*b+12*w*z+12*w-48*t*z+12*t-120*b-60*z+240)*
          (4*w*b+6*w*z+6*w+6*t*b+15*t*z+3*t-30*b-15*z-75) := by ring
    _ = 0 := by rw [h.sphereB,h.sphereC,h.edgeB,h.edgeR];ring

theorem System.height (h : System b z w t) : 6*t^3-30*t^2-125*z+125=0 := by
  apply clear (by decide : 0<36)
  rw [Nat.cast_ofNat]
  calc
    _ = (15*z+15)*(4*w^2+15*t^2-30*t-225)+
        (20*w+30*t-150)*(2*w*b-3*t*b+3*t*z-3*t+15*b+15*z-15)+
        (-10*w+15*t-75)*(4*w*b+6*w*z+6*w+6*t*b+15*t*z+3*t-30*b-15*z-75)+
        (360-108*t)*(-2*t^2+5*t*z+5*t) := by ring
    _ = 0 := by rw [h.sphereC,h.edgeB,h.edgeR,h.joint];ring

theorem System.quartic (h : System b z w t) : t*(t-5)*(3*t^2-25)=0 := by
  apply clear (by decide : 0<2)
  rw [Nat.cast_ofNat]
  calc
    _ = 25*(-2*t^2+5*t*z+5*t)+t*(6*t^3-30*t^2-125*z+125) := by ring
    _ = 0 := by rw [h.joint,h.height];ring

theorem System.slope (h : System b z w t) :
    (300-20*(3*t))*b = 5*(2*w)*(3*z+3)+2*(3*t)^2-75*(3*z+3) := by
  apply sub_eq_zero.mp
  calc
    _ = 10*(2*w*b-3*t*b+3*t*z-3*t+15*b+15*z-15)-
        5*(4*w*b+6*w*z+6*w+6*t*b+15*t*z+3*t-30*b-15*z-75)+
        9*(-2*t^2+5*t*z+5*t) := by ring
    _ = 0 := by rw [h.edgeB,h.edgeR,h.joint];ring

theorem sq3 : three^2=3 := (pow_two _).trans (BracketedReal.cutSqrt_mul_self pos3.le)
theorem sq6 : six^2=6 := (pow_two _).trans (BracketedReal.cutSqrt_mul_self pos6.le)

include em in
theorem heights (h : System b z w t) :
    3*t=0 ∨ 3*t=15 ∨ 3*t=5*three ∨ 3*t= -(5*three) := by
  rcases split_zero em h.quartic with a|a
  · rcases split_zero em a with e|e
    · exact .inl (by rw [e,mul_zero])
    exact .inr (.inl (by rw [sub_eq_zero.mp e];ring))
  right;right
  apply two_square em
  calc
    _ = 3*(3*t^2-25)+25*3 := by ring
    _ = _ := by rw [a,mul_pow,sq3];ring

end PHI1Paper.CyclicEight
