module
public import PHI1Paper.EightRoots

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

def prescribed (i j : V) : Int :=
  if i=j then (if i.val<6 then 5 else 25) else if i.val<6 ∧ j.val<6 then -1 else 5
def card2 (i : V) := (card (label i)).choose 2
def denom (i j : V) := Nat.choose 4 2 * denominator (label i) * denominator (label j)

theorem tab_nested : ∀ i j, Below (label i) (label j) →
    (denom i j:Int)*prescribed i j=150*((Nat.choose 4 2:Int)*card2 i-(card2 i:Int)*card2 j) :=
  by decide +kernel
theorem tab_disjoint : ∀ i j, ClusterHeights.Disjoint (label i) (label j) →
    (denom i j:Int)*prescribed i j=150*(-(card2 i:Int)*card2 j) := by
  unfold ClusterHeights.Disjoint Member
  decide +kernel

theorem prescribed_sym : ∀ i j, prescribed i j=prescribed j i := by decide +kernel

theorem dot_entry {i j : V} (h : Compat (label i) (label j)) :
    150*completion (label i) (label j)=(prescribed i j:C) := by
  have p (i j : V) : 0<denom i j := Nat.mul_pos
    (Nat.mul_pos (by decide : 0<Nat.choose 4 2) (denominator_positive (label_proper i)))
    (denominator_positive (label_proper j))
  have nest (i j : V) (a : Below (label i) (label j)) :
      150*completion (label i) (label j)=(prescribed i j:C) := by
    have e := congrArg (Int.cast : Int → C) (tab_nested i j a)
    simp only [Int.cast_mul,Int.cast_sub,Int.cast_natCast,Int.cast_ofNat,card2] at e
    apply nat_left_cancel (p i j)
    rw [mul_left_comm,e,denom,Nat.cast_mul,Nat.cast_mul,
        nested_entry_cleared four (label_proper i) (label_proper j) a]
  rcases h with d|a|a
  · have e := congrArg (Int.cast : Int → C) (tab_disjoint i j d)
    simp only [Int.cast_mul,Int.cast_neg,Int.cast_natCast,Int.cast_ofNat,card2] at e
    apply nat_left_cancel (p i j)
    rw [mul_left_comm,e,denom,Nat.cast_mul,Nat.cast_mul,
      disjoint_entry_cleared four (label_proper i) (label_proper j) (fun k u => d k u.1 u.2)]
  · exact nest _ _ a
  rw [completion_symmetric,prescribed_sym]
  exact nest _ _ a

def amplify (x : F) : F := fun i => (5*six)*x i

theorem amplify_dot (x y : F) : dot (amplify x) (amplify y)=150*dot x y := by
  rw [dot3,dot3]
  unfold amplify
  calc
    _ = 25*six^2*(x 0*y 0+(x 1*y 1+(x 2*y 2+0))) := by ring
    _ = _ := by rw [sq6];ring

theorem amplify_turn (x : F) : amplify (turn x)=turn (amplify x) := by
  funext k
  rcases cases3 k with rfl|rfl|rfl
  · change 5*six*(-hlf*x 0-sn*x 1)= -hlf*(5*six*x 0)-sn*(5*six*x 1)
    ring
  · change 5*six*(sn*x 0-hlf*x 1)= sn*(5*six*x 0)-hlf*(5*six*x 1)
    ring
  rfl

theorem amplify_first : amplify first= ![(2:C),0,1] := by
  have u : (15:C)*natInverse 15=1 := natInverse_cancel (by decide : 0<15)
  have w : (30:C)*natInverse 30=1 := natInverse_cancel (by decide : 0<30)
  funext k
  rcases cases3 k with rfl|rfl|rfl
  · change 5*six*(six*natInverse 15)=2
    calc
      _ = 5*six^2*natInverse 15 := by ring
      _ = 2*(15*natInverse 15) := by rw [sq6];ring
      _ = _ := by rw [u,mul_one]
  · exact mul_zero _
  change 5*six*(six*natInverse 30)=1
  calc
    _ = 5*six^2*natInverse 30 := by ring
    _ = 30*natInverse 30 := by rw [sq6];ring
    _ = _ := w

def spots (f : ProjectiveTree 4 → F) (i : M) := amplify (f (mark em i))

variable {f : ProjectiveTree 4 → F}

theorem pairs (hf : PreservesFullCells f) (z : f (mark em 0)=0) {i j : V}
    (h : Compat (label i) (label j)) :
    dot (spots em f i.succ) (spots em f j.succ)=(prescribed i j:C) := by
  have w := ray_gram_compatible em four f hf z (slot i) (slot j)
  rw [slot_label,slot_label] at w
  rw [spots,spots,amplify_dot,←dot_entry h]
  exact congrArg (fun x : C => 150*x) (w h)

theorem spots_turn (s : CyclicData em f) (i : M) :
    spots em f (toMarks cycle i)=turn (spots em f i) := by
  have e : mark em (toMarks cycle i)=NormalizedTreeSymmetry.projectiveRelabel cycle (mark em i) :=
    Subtype.ext (mark_move em cycle i)
  rw [spots,e,s.2.2.2,amplify_turn];rfl

end PHI1Paper.CyclicEight
