module
public import PHI1Paper.EightSeparation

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

/-- Pair of rays and two unscaled coefficients. A common factor 1/96 gives
exactly the article's 1/16 after clearing the factor six in the table. -/
structure Sector where
  i : V
  j : V
  a : K
  b : K

open PHI1Equivariance.PermutationRepresentation
def left : Case → Sector :=
  ![⟨2,7,(15,15),(6,0)⟩,⟨2,7,(15,15),(6,0)⟩,⟨0,6,(6,0),(0,0)⟩,⟨0,6,(6,0),(0,0)⟩,
    ⟨0,5,(0,10),(15,-5)⟩,⟨0,5,(0,10),(15,-5)⟩,⟨0,6,(6,0),(0,0)⟩,⟨0,6,(6,0),(0,0)⟩]
def right : Case → Sector :=
  ![⟨5,9,(15,15),(6,0)⟩,⟨5,9,(15,15),(6,0)⟩,⟨2,7,(6,0),(0,0)⟩,⟨4,7,(6,0),(0,0)⟩,
    ⟨2,8,(15,-5),(6,0)⟩,⟨4,9,(15,-5),(6,0)⟩,⟨4,7,(6,0),(0,0)⟩,⟨2,7,(6,0),(0,0)⟩]

def valid (v : Sector) := apart v.i v.j ∧ Quartic.pos 3 v.a=true ∧
  (v.b=num 0 ∨ Quartic.pos 3 v.b=true) ∧ Quartic.pos 3 (minus (num 96) (plus v.a v.b))=true
instance (v : Sector) : Decidable (valid v) := by unfold valid;infer_instance

def mix (i : Case) (v : Sector) : Triple :=
  let x := table i v.i.succ
  let y := table i v.j.succ
  (plus (times v.a x.1) (times v.b y.1),
   plus (times v.a x.2.1) (times v.b y.2.1),
   plus (times v.a x.2.2) (times v.b y.2.2))

theorem crosses : ∀ i, valid (left i) ∧ valid (right i) ∧
    (left i).i≠(right i).i ∧ (left i).i≠(right i).j ∧ mix i (left i)=mix i (right i) :=
  by decide +kernel

theorem mix_formula (i : Case) (v : Sector) (k : Fin 3) :
    unpack (mix i v) k=ev v.a * point i v.i.succ k+ev v.b * point i v.j.succ k := by
  rcases cases3 k with rfl|rfl|rfl
  · exact (ev_add _ _).trans (congrArg₂ (· + ·) (ev_mul _ _) (ev_mul _ _))
  · exact (ev_add _ _).trans (congrArg₂ (· + ·) (ev_mul _ _) (ev_mul _ _))
  exact (ev_add _ _).trans (congrArg₂ (· + ·) (ev_mul _ _) (ev_mul _ _))

include em in
theorem valid_scale {v : Sector} (h : valid v) {t : C} (p : 0<t) :
    0<t*ev v.a ∧ 0≤t*ev v.b ∧ t*ev v.a+t*ev v.b≤96*t := by
  have a := pos em h.2.1
  have b : 0≤ev v.b := by
    rcases h.2.2.1 with e|e
    · rw [e,ev_num,Int.cast_zero]
    exact (pos em e).le
  have u := pos em h.2.2.2
  rw [ev_sub,ev_add,ev_num,Int.cast_ofNat] at u
  exact ⟨CutScalars.product_positive em _ _ p a,mul_nonneg p.le b,
    by rw [←mul_add,mul_comm (96:C)];exact mul_le_mul_of_nonneg_left (Quartic.difference.mp u).le p.le⟩

theorem on_edge (v : FourLink.Id → F) (i j : V) (a b : C) (k : Fin 3) :
    combine v (both i j a b) k=a*v (slot i) k+b*v (slot j) k := by
  rw [combine_apply]
  change dot ((fun l => a*unitCoefficient (slot i) l)+(fun l => b*unitCoefficient (slot j) l)) _=_
  rw [dot_add_left,dot_scale_left,dot_scale_left,dot_unit_left,dot_unit_left]

def weights (v : Sector) (t : C) := both v.i v.j (t*ev v.a) (t*ev v.b)

theorem images (i : Case) (v : Sector) (t : C) {x : ProjectiveTree 4}
    (h : coordinates x.val=weights v t) : grow (model i x)=t • unpack (mix i v) := by
  funext k
  change 6*(5*six*combine (family i) (coordinates x.val) k) = t*unpack (mix i v) k
  rw [h,weights,on_edge,mix_formula,←at_slot,←at_slot]
  unfold grow amplify
  ring

include em in
theorem weight_ne (i : Case) {t : C} (p : 0<t) :
    weights (left i) t ≠ weights (right i) t := by
  intro h
  obtain ⟨a,_,u,v,_⟩ := crosses i
  have e := congrFun h (slot (left i).i)
  rw [weights,weights,at_first ((petersen _ _).mp a.1).1,elsewhere u v] at e
  exact (valid_scale em a p).1.ne' e

end PHI1Paper.CyclicEight
