module
public import PHI1Paper.CyclicApex
@[expose] public section
namespace PHI1Paper.Shape
open PhiMeans.ChoiceFree PHI1ACFree
open PHI1Choice.FiniteGram PHI1ACFree.PSDGram
open SourceCentering NormalizedCompletion SourceConeMetric
open ProperTreeCoordinates TreeRayPoints GeneralTreeGram ProjectiveGramClassification
open GeneralConeGram ConeAxis ConeGramClassification FourLink
set_option autoImplicit false
set_option maxHeartbeats 2000000
set_option maxRecDepth 5000
local notation "C" => CutReal
local notation "F" => Fin 3 → CutReal
local notation "four" => (by decide : 2≤4)
private local instance : IsOrderedRing C := CutScalars.orderedRing
variable (em : ∀ P : Prop, P ∨ ¬P)

attribute [local instance 4000] smallAll smallSome
def cycle : Equiv.Perm (Fin 4) where
  toFun := ![1,2,0,3]
  invFun := ![2,0,1,3]
  left_inv := by unfold Function.LeftInverse;decide
  right_inv := by unfold Function.RightInverse Function.LeftInverse;decide

theorem cycles : ∀ i, cycle (cycle (cycle i))=i := by decide
theorem move12 : toMarks cycle 1=4 := by decide
def hlf := natInverse 2
def sn := three*hlf
def turn (x : F) : F := ![-hlf*x 0-sn*x 1,sn*x 0-hlf*x 1,x 2]
theorem half2 : 2*hlf=1 := by rw [mul_comm]; exact inverse_two
theorem sin_sq : sn*sn=1-hlf*hlf := by
  have u : three*three=3 := BracketedReal.cutSqrt_mul_self _
  rw [sn,mul_mul_mul_comm, u]
  calc
    _ = (2*hlf)*(2*hlf)-hlf*hlf := by ring
    _ = _ := by rw [half2,one_mul]

theorem cases3 (i : Fin 3) : i=0 ∨ i=1 ∨ i=2 := by omega

theorem turn_first : turn first=rotated := by
  have eq : six*natInverse 15=2*(six*natInverse 30) := by
    apply cancel30_eq
    have k := scale_inv (by decide : 2*15=30) (by decide)
    have r := natInverse_cancel (by decide : 0<30)
    rw [Nat.cast_ofNat,Nat.cast_ofNat] at k
    rw [Nat.cast_ofNat] at r
    rw [mul_left_comm (30:C) six,k,mul_left_comm (30:C) 2,mul_left_comm (30:C) six,r]
    ring
  have z : hlf*(six*natInverse 15)=six*natInverse 30 := by
    rw [eq,mul_left_comm,←mul_assoc,half2,one_mul]
  funext i
  rcases cases3 i with rfl|rfl|rfl
  · change -hlf*(six*natInverse 15)-sn*0= -(six*natInverse 30)
    exact (show _= -(hlf*(six*natInverse 15)) by ring).trans (congrArg Neg.neg z)
  · change sn*(six*natInverse 15)-hlf*0=three*(six*natInverse 30)
    rw [sn,mul_assoc,z,mul_zero,sub_zero]
  rfl

theorem turn_dot (x y : F) : dot (turn x) (turn y)=dot x y := by
  change (-hlf*x 0-sn*x 1)*(-hlf*y 0-sn*y 1)+
    ((sn*x 0-hlf*x 1)*(sn*y 0-hlf*y 1)+(x 2*y 2+0))=_
  rw [dot3]
  calc
    _ = (hlf*hlf+sn*sn)*(x 0*y 0+x 1*y 1)+x 2*y 2 := by ring
    _ = _ := by rw [sin_sq];ring

theorem turn_twice (x : F) :
    turn (turn x)= ![-hlf*x 0+sn*x 1,-sn*x 0-hlf*x 1,x 2] := by
  have q : hlf*hlf-sn*sn= -hlf := by
    rw [sin_sq]
    calc
      _ = (2*hlf)*hlf-1 := by ring
      _ = _ := by rw [half2,one_mul,←sub_eq_zero];exact (show hlf-1- -hlf=2*hlf-1 by ring).trans (by rw [half2,sub_self])
  funext i
  rcases cases3 i with rfl|rfl|rfl
  · change -hlf*(-hlf*x 0-sn*x 1)-sn*(sn*x 0-hlf*x 1)= -hlf*x 0+sn*x 1
    calc
      _ = (hlf*hlf-sn*sn)*x 0+(2*hlf)*sn*x 1 := by ring
      _ = _ := by rw [q,half2,one_mul]
  · change sn*(-hlf*x 0-sn*x 1)-hlf*(sn*x 0-hlf*x 1)= -sn*x 0-hlf*x 1
    calc
      _ = -(2*hlf)*sn*x 0+(hlf*hlf-sn*sn)*x 1 := by ring
      _ = _ := by rw [q,half2];ring
  rfl

theorem turn_cube (x : F) : turn (turn (turn x))=x := by
  rw [turn_twice x]
  funext i
  rcases cases3 i with rfl|rfl|rfl
  · change -hlf*(-hlf*x 0+sn*x 1)-sn*(-sn*x 0-hlf*x 1)=x 0
    calc
      _ = (hlf*hlf+sn*sn)*x 0 := by ring
      _ = _ := by rw [sin_sq];ring
  · change sn*(-hlf*x 0+sn*x 1)-hlf*(-sn*x 0-hlf*x 1)=x 1
    calc
      _ = (hlf*hlf+sn*sn)*x 1 := by ring
      _ = _ := by rw [sin_sq];ring
  rfl

theorem turn_linear (t : C) (x y : F) : turn (t • x+y)=t • turn x+turn y := by
  funext i
  rcases cases3 i with rfl|rfl|rfl
  · change -hlf*(t*x 0+y 0)-sn*(t*x 1+y 1)=t*(-hlf*x 0-sn*x 1)+(-hlf*y 0-sn*y 1);ring
  · change sn*(t*x 0+y 0)-hlf*(t*x 1+y 1)=t*(sn*x 0-hlf*x 1)+(sn*y 0-hlf*y 1);ring
  rfl

theorem turn_combine {r : ℕ} (v : Fin r → F) (a : Fin r → C) :
    turn (combine v a)=combine (fun i => turn (v i)) a := by
  induction r with
  | zero =>
    change turn 0=0
    funext i
    rcases cases3 i with rfl|rfl|rfl
    · change -hlf*0-sn*0=0;ring
    · change sn*0-hlf*0=0;ring
    rfl
  | succ r ih =>
    change turn (a 0 • v 0+combine (fun i => v i.succ) (fun i => a i.succ))=
      a 0 • turn (v 0)+combine (fun i => turn (v i.succ)) (fun i => a i.succ)
    rw [turn_linear,ih]

end PHI1Paper.Shape
