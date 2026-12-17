module
public import PHI1Paper.EightElimination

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

abbrev Case := Fin 8

def heightC : Case → C := ![-(5*three),-(5*three),0,0,5*three,5*three,15,15]
def sideC : Case → C := ![5*three-5,-(5*three-5),15,-15,5*three+5,-(5*three+5),0,0]
def heightB : Case → C := ![-2*three-3,-2*three-3,3,3,2*three-3,2*three-3,3,3]
def sideB : Case → C := ![three-1,1,0,-3,1,-three-1,-3,0]

def Code (i : Case) (b z w t : C) :=
  3*t=heightC i ∧ 2*w=sideC i ∧ 3*z=heightB i ∧ b=sideB i

variable {b z w t a : C}

theorem cub3 : three^3=3*three := by rw [pow_succ,sq3]

theorem recover (h : System b z w t) (ha : 3*t=a) {v e : C}
    (c : 375*(e-3)=2*a^3-30*a^2)
    (s : 3*v^2=675+30*a-5*a^2) :
    3*z=e ∧ (2*w)^2=v^2 := by
  rw [←ha] at c s
  constructor
  · apply sub_eq_zero.mp
    apply clear (by decide : 0<375)
    rw [Nat.cast_ofNat]
    calc
      _ = -9*(6*t^3-30*t^2-125*z+125)+(2*(3*t)^3-30*(3*t)^2)-375*(e-3) := by ring
      _ = 0 := by rw [h.height,c];ring
  apply nat_left_cancel (by decide : 0<3)
  rw [Nat.cast_ofNat,s]
  apply sub_eq_zero.mp
  calc
    _ = 3*(4*w^2+15*t^2-30*t-225) := by ring
    _ = 0 := by rw [h.sphereC,mul_zero]

theorem solve (h : System b z w t) (ha : 3*t=a) {e v r : C}
    (he : 3*z=e) (hv : 2*w=v) (q : a^2=75 ∨ a=0)
    (ok : (300-20*a)*r=5*v*(e+3)+2*a^2-75*(e+3)) : b=r := by
  have g := h.slope
  rw [ha,he,hv,←ok] at g
  rcases q with u|u
  · apply nat_left_cancel (by decide : 0<60000)
    have k : (60000:C)=(300+20*a)*(300-20*a) := by
      calc
        _ = 90000-400*a^2 := by rw [u];ring
        _ = _ := by ring
    rw [Nat.cast_ofNat,k,mul_assoc,g,mul_assoc]
  rw [u,mul_zero,sub_zero] at g
  apply nat_left_cancel (by decide : 0<300)
  rw [Nat.cast_ofNat];exact g

include em in
theorem classified (h : System b z w t) : ∃ i, Code i b z w t := by
  rcases heights em h with ha|ha|ha|ha
  · obtain ⟨e,s⟩ := recover h ha (e:=3) (v:=15) (by ring) (by ring)
    rcases two_square em s with f|f
    · exact ⟨2,ha,f,e,solve h ha e f (.inr rfl) (r:=0) (by ring)⟩
    exact ⟨3,ha,f,e,solve h ha e f (.inr rfl) (r:= -3) (by ring)⟩
  · obtain ⟨e,s⟩ := recover h ha (e:=3) (v:=0) (by ring) (by ring)
    have f : 2*w=0 := (two_square em s).elim id (fun l => l.trans neg_zero)
    have p : z=1 := by
      apply nat_left_cancel (by decide : 0<3)
      rw [Nat.cast_ofNat,mul_one];exact e
    have r := h.sphereB
    rw [p] at r
    have a1 : b*(b- -3)=0 := by
      apply clear (by decide : 0<4)
      rw [Nat.cast_ofNat]
      exact (show 4*(b*(b- -3))=4*b^2+6*b*1+6*b+6*(1:C)^2+6*1-12 by ring).trans r
    rcases split_zero em a1 with u|u
    · exact ⟨7,ha,f,e,u⟩
    exact ⟨6,ha,f,e,sub_eq_zero.mp u⟩
  · have hh : (5*three)^2=75 := by rw [mul_pow,sq3];ring
    have v : (5*three)^3=375*three := by rw [mul_pow,cub3];ring
    obtain ⟨e,s⟩ := recover h ha (e:=2*three-3) (v:=5*three+5)
      (by rw [hh,v];ring) (by rw [add_sq,hh];ring)
    rcases two_square em s with f|f
    · refine ⟨4,ha,f,e,solve h ha e f (.inl hh) (r:=1) ?_⟩
      rw [hh]
      exact sub_eq_zero.mp ((show _= -50*(three^2-3) by ring).trans (by rw [sq3];ring))
    refine ⟨5,ha,f,e,solve h ha e f (.inl hh) (r:= -three-1) ?_⟩
    rw [hh]
    exact sub_eq_zero.mp ((show _=150*(three^2-3) by ring).trans (by rw [sq3];ring))
  have hh : (-(5*three))^2=75 := by rw [neg_sq,mul_pow,sq3];ring
  have v : (-(5*three))^3= -375*three := by
    calc
      _ = -125*three^3 := by ring
      _ = _ := by rw [cub3];ring
  obtain ⟨e,s⟩ := recover h ha (e:= -2*three-3) (v:=5*three-5) (by rw [hh,v];ring)
    (by rw [sub_sq,hh,mul_pow,sq3];ring)
  rcases two_square em s with f|f
  · refine ⟨0,ha,f,e,solve h ha e f (.inl hh) (r:=three-1) ?_⟩
    rw [hh]
    exact sub_eq_zero.mp ((show _=150*(three^2-3) by ring).trans (by rw [sq3];ring))
  refine ⟨1,ha,f,e,solve h ha e f (.inl hh) (r:=1) ?_⟩
  rw [hh]
  exact sub_eq_zero.mp ((show _= -50*(three^2-3) by ring).trans (by rw [sq3];ring))

end PHI1Paper.CyclicEight
