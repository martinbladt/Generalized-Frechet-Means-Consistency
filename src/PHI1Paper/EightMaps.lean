module
public import PHI1Paper.EightTable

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

open ProperTreeSymmetry
def grow (x : F) : F := fun k => 6*amplify x k
def shrink (x : F) : F := fun k => (six*natInverse 180)*x k

theorem undo (x : C) : 6*(5*six*(six*natInverse 180*x))=x := by
  calc
    _ = 30*six^2*natInverse 180*x := by ring
    _ = (180*natInverse 180)*x := by rw [sq6];ring
    _ = x := by rw [show (180:C)*natInverse 180=1 from natInverse_cancel (by decide : 0<180),one_mul]

theorem grow_shrink (x : F) : grow (shrink x)=x := funext (fun _ => undo _)
theorem shrink_grow (x : F) : shrink (grow x)=x := by
  funext k
  exact (show six*natInverse 180*(6*(5*six*x k))=6*(5*six*(six*natInverse 180*x k)) by
    ring).trans (undo _)

theorem grow_inj : Function.Injective grow :=
  fun x y h => (shrink_grow x).symm.trans ((congrArg shrink h).trans (shrink_grow y))

theorem grow_turn (x : F) : grow (turn x)=turn (grow x) := by
  funext k
  rw [grow,amplify_turn]
  rcases cases3 k with rfl|rfl|rfl
  · change 6*(-hlf*amplify x 0-sn*amplify x 1)= -hlf*(6*amplify x 0)-sn*(6*amplify x 1)
    ring
  · change 6*(sn*amplify x 0-hlf*amplify x 1)=sn*(6*amplify x 0)-hlf*(6*amplify x 1)
    ring
  rfl

theorem grow_dot (x y : F) : dot (grow x) (grow y)=36*(150*dot x y) := by
  rw [←amplify_dot,dot3,dot3]
  unfold grow
  ring

def family (i : Case) (j : FourLink.Id) := shrink (point i (decodeLabel (cluster j)).succ)
def model (i : Case) := ProperTreeCoordinates.map (family i)
theorem at_slot (i : Case) (v : V) : grow (family i (slot v))=point i v.succ := by
  rw [family,slot_label,decode_label,grow_shrink]

theorem at_mark (i : Case) (m : M) : grow (model i (mark em m))=point i m := by
  cases m using Fin.cases with
  | zero =>
    change grow (ProperTreeCoordinates.map _ (star em four))=_
    rw [map_star,point,(fixed i).1]
    have z : ev (num 0)=0 := (ev_num _).trans Int.cast_zero
    funext k
    rcases cases3 k with rfl|rfl|rfl <;> exact (show (6:C)*(5*six*0)=0 by ring).trans z.symm
  | succ v =>
    change grow (ProperTreeCoordinates.map _ (clusterPoint em four (slot v)))=_
    rw [map_clusterPoint,at_slot]

theorem model_compatible (i : Case) : CompatibleEntries (gram (family i)) := by
  intro j k
  obtain ⟨a,rfl⟩ := slot_onto j
  obtain ⟨b,rfl⟩ := slot_onto k
  rw [slot_label,slot_label]
  intro h
  have e := edges i a b h
  rw [←at_slot,←at_slot,grow_dot,←dot_entry h] at e
  exact nat_left_cancel (by decide : 0<150) (nat_left_cancel (by decide : 0<36) e)

include em in
theorem cells (i : Case) : PreservesFullCells (model i) :=
  constructed_map_preserves_full_cells em four _ (model_compatible i) (family i) (fun _ _ => rfl)

theorem family_turn (i : Case) (a : FourLink.Id) :
    family i (indexPermutation cycle a)=turn (family i a) := by
  obtain ⟨j,rfl⟩ := slot_onto a
  apply grow_inj
  rw [grow_turn,at_slot,family,cluster_indexPermutation,slot_label,grow_shrink]
  exact cyclic i j.succ

include em in
theorem turn_model (i : Case) (d : ProjectiveTree 4) :
    model i (NormalizedTreeSymmetry.projectiveRelabel cycle d)=turn (model i d) := by
  unfold model ProperTreeCoordinates.map
  rw [coordinates_relabel em four,turn_combine]
  rw [PHI1Equivariance.PermutationAction.combine_permute]
  exact congrArg (fun v => combine v (coordinates d.val)) (funext (family_turn i))

theorem normalized (i : Case) : CyclicData em (model i) := by
  refine ⟨map_star em four _,grow_inj ?_,grow_inj ?_,turn_model em i⟩
  · rw [at_mark,point,(fixed i).2.2]
    have z : ev (num 0)=0 := (ev_num _).trans Int.cast_zero
    funext k
    rcases cases3 k with rfl|rfl|rfl
    · exact z.trans (by change 0=6*(5*six*0);ring)
    · exact z.trans (by change 0=6*(5*six*0);ring)
    change ev (num 30)=6*(5*six*(six*natInverse 6))
    rw [ev_num,Int.cast_ofNat]
    calc
      _ = 30*(6*natInverse 6) := by rw [show (6:C)*natInverse 6=1 from natInverse_cancel (by decide : 0<6),mul_one]
      _ = 30*six^2*natInverse 6 := by rw [sq6];ring
      _ = _ := by ring
  rw [at_mark,point,(fixed i).2.1]
  funext k
  rw [grow,amplify_first]
  rcases cases3 k with rfl|rfl|rfl
  · change ev (num 12)=6*2
    rw [ev_num,Int.cast_ofNat];ring
  · change ev (num 0)=6*0
    rw [ev_num,Int.cast_zero,mul_zero]
  change ev (num 6)=6*1
  rw [ev_num,Int.cast_ofNat,mul_one]

end PHI1Paper.CyclicEight
