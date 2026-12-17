module
public import PHI1Paper.EightPairing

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

structure Equations (u v : F) : Prop where
  sizeB : dot u u=5
  sizeC : dot v v=25
  balanced : dot ![(2:C),0,1] (turn (turn u))= -1
  nested : dot ![(2:C),0,1] v=5
  left : dot u v=5
  right : dot (turn u) v=5

variable {u v : F} {f : ProjectiveTree 4 → F}

theorem equations (h : PreservesFullCells f) (s : CyclicData em f) :
    Equations (spots em f 3) (spots em f 8) := by
  have a : spots em f 1= ![(2:C),0,1] := by rw [spots,s.2.2.1,amplify_first]
  have b : spots em f 5=turn (spots em f 3) := by
    simpa only [show toMarks cycle 3=5 by decide] using spots_turn em s 3
  have c : spots em f 6=turn (spots em f 5) := by
    simpa only [show toMarks cycle 5=6 by decide] using spots_turn em s 5
  have r (i j : V) (e : Compat (label i) (label j)) (k : Int) (p : prescribed i j=k) :
      dot (spots em f i.succ) (spots em f j.succ)=(k:C) := by rw [pairs em h s.1 e,p]
  constructor
  · exact (r 2 2 (.inr (.inl (below_refl _))) 5 (by decide)).trans (by rw [Int.cast_ofNat])
  · exact (r 7 7 (.inr (.inl (below_refl _))) 25 (by decide)).trans (by rw [Int.cast_ofNat])
  · rw [←a,←b,←c]
    exact (r 0 5 (.inl (by unfold ClusterHeights.Disjoint Member;decide)) (-1) (by decide)).trans
      (by rw [Int.cast_neg,Int.cast_one])
  · rw [←a]
    exact (r 0 7 (.inr (.inl (by decide))) 5 (by decide)).trans (by rw [Int.cast_ofNat])
  · exact (r 2 7 (.inr (.inl (by decide))) 5 (by decide)).trans (by rw [Int.cast_ofNat])
  rw [←b]
  exact (r 4 7 (.inr (.inl (by decide))) 5 (by decide)).trans (by rw [Int.cast_ofNat])

theorem Equations.x (h : Equations u v) : u 0=three*u 1+u 2+1 := by
  have r := h.balanced
  rw [turn_twice] at r
  change 2*(-hlf*u 0+sn*u 1)+(0*(-sn*u 0-hlf*u 1)+(1*u 2+0))= -1 at r
  rw [sn] at r
  apply sub_eq_zero.mp
  calc
    _ = -(2*(-hlf*u 0+three*hlf*u 1)+(0*(-(three*hlf)*u 0-hlf*u 1)+(1*u 2+0))) - 1 +
         (1-2*hlf)*(u 0-three*u 1) := by ring
    _ = 0 := by rw [r,half2];ring

theorem Equations.X (h : Equations u v) : 2*v 0=5-v 2 := by
  have e := h.nested
  change 2*v 0+(0*v 1+(1*v 2+0))=5 at e
  rw [zero_mul,one_mul,zero_add,add_zero] at e
  exact eq_sub_of_add_eq e

theorem Equations.rot (h : Equations u v) :
    -(u 0+three*u 1)*v 0+(three*u 0-u 1)*v 1+2*u 2*v 2=10 := by
  have a := h.right
  change (-hlf*u 0-sn*u 1)*v 0+((sn*u 0-hlf*u 1)*v 1+(u 2*v 2+0))=5 at a
  rw [sn] at a
  calc
    _ = 2*((-hlf*u 0-three*hlf*u 1)*v 0+
      ((three*hlf*u 0-hlf*u 1)*v 1+(u 2*v 2+0)))+
      (1-2*hlf)*(-(u 0+three*u 1)*v 0+(three*u 0-u 1)*v 1) := by ring
    _ = _ := by rw [half2,a];ring

theorem Equations.reduce (h : Equations u v) :
    System (three*u 1) (u 2) (three*v 1) (v 2) := by
  have h1 := h.sizeB
  have h2 := h.sizeC
  have h3 := h.left
  have h4 := h.rot
  rw [dot3,h.x] at h1 h3
  rw [dot3] at h2
  rw [h.x] at h4
  constructor
  · calc
      _ = 3*((three*u 1+u 2+1)*(three*u 1+u 2+1)+(u 1*u 1+(u 2*u 2+0))-5)+
          (three^2-3)*(u 1)^2 := by ring
      _ = 0 := by rw [h1,sq3];ring
  · calc
      _ = 12*(v 0*v 0+(v 1*v 1+(v 2*v 2+0))-25)+4*(three^2-3)*(v 1)^2+
          3*((5-v 2)^2-(2*v 0)^2) := by ring
      _ = 0 := by rw [h2,sq3,h.X];ring
  · calc
      _ = 6*((three*u 1+u 2+1)*v 0+(u 1*v 1+(u 2*v 2+0))-5)+
          2*(three^2-3)*u 1*v 1+3*(three*u 1+u 2+1)*((5-v 2)-2*v 0) := by ring
      _ = 0 := by rw [h3,sq3,h.X];ring
  calc
    _ = 6*(-(three*u 1+u 2+1+three*u 1)*v 0+
        (three*(three*u 1+u 2+1)-u 1)*v 1+2*u 2*v 2-10)-
        2*(three^2-3)*u 1*v 1-3*(three*u 1+u 2+1+three*u 1)*((5-v 2)-2*v 0) := by ring
    _ = 0 := by rw [h4,sq3,h.X];ring

theorem parameters (h : PreservesFullCells f) (s : CyclicData em f) :
    let u := spots em f 3
    let v := spots em f 8
    ∃ i, Code i (three*u 1) (u 2) (three*v 1) (v 2) :=
  classified em (equations em h s).reduce

end PHI1Paper.CyclicEight
