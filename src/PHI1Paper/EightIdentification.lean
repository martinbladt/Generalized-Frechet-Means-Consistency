module
public import PHI1Paper.EightMaps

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

theorem cases8 : ∀ i : Case, i=0 ∨ i=1 ∨ i=2 ∨ i=3 ∨ i=4 ∨ i=5 ∨ i=6 ∨ i=7 := by decide

theorem coordinates_table (i : Case) :
    point i 8 2=2*heightC i ∧ three*point i 8 1=3*sideC i ∧
    point i 3 2=2*heightB i ∧ three*point i 3 1=6*sideB i := by
  rcases cases8 i with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · change ev (0,-10)=2*(-(5*three)) ∧ three*ev (15,-5)=3*(5*three-5) ∧
        ev (-6,-4)=2*(-2*three-3) ∧ three*ev (6,-2)=6*(three-1)
    simp only [ev,Quartic.val,Int.cast_ofNat,Int.cast_neg,Int.cast_zero]
    refine ⟨?_,?_,?_,?_⟩ <;> apply sub_eq_zero.mp <;> ring_nf <;> try rw [sq3]
    all_goals ring
  · change ev (0,-10)=2*(-(5*three)) ∧ three*ev (-15,5)=3*(-(5*three-5)) ∧
        ev (-6,-4)=2*(-2*three-3) ∧ three*ev (0,2)=6*(1)
    simp only [ev,Quartic.val,Int.cast_ofNat,Int.cast_neg,Int.cast_zero]
    refine ⟨?_,?_,?_,?_⟩ <;> apply sub_eq_zero.mp <;> ring_nf <;> try rw [sq3]
    all_goals ring
  · change ev (0,0)=2*(0) ∧ three*ev (0,15)=3*(15) ∧
        ev (6,0)=2*(3) ∧ three*ev (0,0)=6*(0)
    simp only [ev,Quartic.val,Int.cast_ofNat,Int.cast_zero]
    refine ⟨?_,?_,?_,?_⟩ <;> apply sub_eq_zero.mp <;> ring_nf; rw [sq3]
    all_goals ring
  · change ev (0,0)=2*(0) ∧ three*ev (0,-15)=3*(-15) ∧
        ev (6,0)=2*(3) ∧ three*ev (0,-6)=6*(-3)
    simp only [ev,Quartic.val,Int.cast_ofNat,Int.cast_neg,Int.cast_zero]
    refine ⟨?_,?_,?_,?_⟩ <;> apply sub_eq_zero.mp <;> ring_nf <;> try rw [sq3]
    all_goals ring
  · change ev (0,10)=2*(5*three) ∧ three*ev (15,5)=3*(5*three+5) ∧
        ev (-6,4)=2*(2*three-3) ∧ three*ev (0,2)=6*(1)
    simp only [ev,Quartic.val,Int.cast_ofNat,Int.cast_neg,Int.cast_zero]
    refine ⟨?_,?_,?_,?_⟩ <;> apply sub_eq_zero.mp <;> ring_nf <;> try rw [sq3]
    all_goals ring
  · change ev (0,10)=2*(5*three) ∧ three*ev (-15,-5)=3*(-(5*three+5)) ∧
        ev (-6,4)=2*(2*three-3) ∧ three*ev (-6,-2)=6*(-three-1)
    simp only [ev,Quartic.val,Int.cast_ofNat,Int.cast_neg,Int.cast_zero]
    refine ⟨?_,?_,?_,?_⟩ <;> apply sub_eq_zero.mp <;> ring_nf <;> try rw [sq3]
    all_goals ring
  · change ev (30,0)=2*(15) ∧ three*ev (0,0)=3*(0) ∧
        ev (6,0)=2*(3) ∧ three*ev (0,-6)=6*(-3)
    simp only [ev,Quartic.val,Int.cast_ofNat,Int.cast_neg,Int.cast_zero]
    refine ⟨?_,?_,?_,?_⟩ <;> apply sub_eq_zero.mp <;> ring_nf; rw [sq3]
    all_goals ring
  · change ev (30,0)=2*(15) ∧ three*ev (0,0)=3*(0) ∧
        ev (6,0)=2*(3) ∧ three*ev (0,0)=6*(0)
    simp only [ev,Quartic.val,Int.cast_ofNat,Int.cast_zero]
    refine ⟨?_,?_,?_,?_⟩ <;> apply sub_eq_zero.mp <;> ring_nf

theorem model_code (i : Case) :
    let u := spots em (model i) 3
    let v := spots em (model i) 8
    Code i (three*u 1) (u 2) (three*v 1) (v 2) := by
  have p := coordinates_table i
  rw [←at_mark em,←at_mark em] at p
  have r (x y : C) (h : 6*x=2*y) : 3*x=y := by
    apply nat_left_cancel (by decide : 0<2)
    rw [Nat.cast_ofNat,←h];ring
  have t (x y : C) (h : three*(6*x)=3*y) : 2*(three*x)=y := by
    apply nat_left_cancel (by decide : 0<3)
    rw [Nat.cast_ofNat,←h];ring
  refine ⟨r _ _ p.1,t _ _ p.2.1,r _ _ p.2.2.1,?_⟩
  apply nat_left_cancel (by decide : 0<6)
  rw [Nat.cast_ofNat,←p.2.2.2]
  unfold grow spots
  ring

theorem cancel3 {u v : C} (h : three*u=three*v) : u=v := by
  apply nat_left_cancel (by decide : 0<3)
  rw [Nat.cast_ofNat,←sq3,pow_two,mul_assoc,h,mul_assoc]

theorem same {i : Case} {u v u' v' : F}
    (h : Equations u v) (g : Equations u' v')
    (a : Code i (three*u 1) (u 2) (three*v 1) (v 2))
    (b : Code i (three*u' 1) (u' 2) (three*v' 1) (v' 2)) : u=u' ∧ v=v' := by
  have c1 : u 1=u' 1 := cancel3 (a.2.2.2.trans b.2.2.2.symm)
  have c2 : u 2=u' 2 := nat_left_cancel (by decide : 0<3) (a.2.2.1.trans b.2.2.1.symm)
  have d1 : v 1=v' 1 := cancel3 (nat_left_cancel (by decide : 0<2) (a.2.1.trans b.2.1.symm))
  have d2 : v 2=v' 2 := nat_left_cancel (by decide : 0<3) (a.1.trans b.1.symm)
  constructor
  · funext k
    rcases cases3 k with rfl|rfl|rfl
    · rw [h.x,g.x,c1,c2]
    · exact c1
    exact c2
  funext k
  rcases cases3 k with rfl|rfl|rfl
  · apply nat_left_cancel (by decide : 0<2)
    rw [Nat.cast_ofNat,h.X,g.X,d2]
  · exact d1
  exact d2

variable {f g : ProjectiveTree 4 → F}

theorem propagation (u : CyclicData em f) (v : CyclicData em g)
    (b : spots em f 3=spots em g 3) (c : spots em f 8=spots em g 8) :
    ∀ j : M, f (mark em j)=g (mark em j) := by
  have step (i j : M) (e : toMarks cycle i=j) (a : spots em f i=spots em g i) :
      spots em f j=spots em g j := by rw [←e,spots_turn em u,spots_turn em v,a]
  have a : spots em f 1=spots em g 1 := by rw [spots,spots,u.2.2.1,v.2.2.1]
  have qa := step 1 4 (by decide) a
  have qb := step 3 5 (by decide) b
  have qc := step 8 10 (by decide) c
  intro j
  apply grow_inj
  suffices spots em f j=spots em g j from funext (fun k => congrArg (fun x : F => 6*x k) this)
  rcases (by decide : ∀ n : M, n=0 ∨ n=1 ∨ n=2 ∨ n=3 ∨ n=4 ∨ n=5 ∨ n=6 ∨ n=7 ∨ n=8 ∨ n=9 ∨ n=10) j with
    rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · rw [spots,spots,u.1,v.1]
  · exact a
  · exact step 4 2 (by decide) qa
  · exact b
  · exact qa
  · exact qb
  · exact step 5 6 (by decide) qb
  · rw [spots,spots,u.2.1,v.2.1]
  · exact c
  · exact step 10 9 (by decide) qc
  exact qc

theorem exhaustive (u : CyclicData em f) (p : PreservesFullCells f) : ∃ i, f=model i := by
  obtain ⟨i,q⟩ := parameters em p u
  obtain ⟨a,b⟩ := same (equations em p u) (equations em (cells em i) (normalized em i))
    q (model_code em i)
  have g := propagation em u (normalized em i) a b
  have eq : rayImages em four f=rayImages em four (model i) := by
    funext j
    obtain ⟨k,rfl⟩ := slot_onto j
    exact g k.succ
  exact ⟨i,(full_cell_map_reconstruction em four f p u.1).trans
    ((congrArg ProperTreeCoordinates.map eq).trans
      (full_cell_map_reconstruction em four _ (cells em i) (normalized em i).1).symm)⟩

end PHI1Paper.CyclicEight
