module
public import PHI1Paper.EightAxis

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

def mirror (x : F) : F := ![x 0,-x 1,x 2]

theorem mirror_cube (x : F) : mirror (mirror x)=x := by
  funext k
  rcases cases3 k with rfl|rfl|rfl
  · rfl
  · exact neg_neg _
  rfl

theorem mirror_dot (x y : F) : dot (mirror x) (mirror y)=dot x y := by
  change x 0*y 0+(-x 1* -y 1+(x 2*y 2+0))=_
  rw [dot3];ring

theorem mirror_fixed (x : F) (e : x 1=0) : mirror x=x := by
  funext k
  rcases cases3 k with rfl|rfl|rfl
  · rfl
  · change -x 1=x 1;rw [e,neg_zero]
  rfl

variable {T : F → F}

theorem Axis.reflected (h : Axis T) : Axis (fun x => mirror (T (mirror x))) := by
  refine ⟨fun x y => (mirror_dot _ _).trans ((h.iso _ _).trans (mirror_dot x y)),?_,?_,?_⟩
  · intro x
    rw [mirror_cube,mirror_cube,h.cube,mirror_cube]
  · obtain ⟨x,e⟩ := h.nontrivial
    refine ⟨mirror x,fun m => e ?_⟩
    have q := congrArg mirror m
    rwa [mirror_cube,mirror_cube] at q
  rw [mirror_fixed pole rfl,h.fixed,mirror_fixed pole rfl]

include em in
theorem Axis.oriented (h : Axis T) (sign : T ex 1=sn) (x : F) : T x=turn x := by
  obtain ⟨a,b,c,_⟩ := h.orbit em
  have v : T ex 2=0 := h.vertical em ex
  have w : T (T ex) 2=0 := (h.vertical em _).trans v
  have z := h.iso x (T (T ex))
  rw [h.cube,dot_x,dot3,a,b,c,sign,w] at z
  have u : T x 0= -hlf*x 0-sn*x 1 := z.trans (by ring)
  have f := h.iso x ex
  rw [dot_x,dot3,c,sign,u,v] at f
  funext k
  rcases cases3 k with rfl|rfl|rfl
  · exact u
  · change T x 1=sn*x 0-hlf*x 1
    apply sub_eq_zero.mp
    have p : 0<sn := CutScalars.product_positive em _ _ (root_positive pos3)
      (natInverse_positive (by decide : 0<2))
    apply cancel_pos em p
    calc
      _ = ((-hlf*x 0-sn*x 1)* -hlf+(T x 1*sn+(T x 2*0+0)))-
          (hlf*hlf+sn*sn)*x 0 := by ring
      _ = _ := by rw [f,sin_sq];ring
  exact h.vertical em _

def align (b : Bool) (x : F) := if b then mirror x else x

theorem align_twice (b : Bool) (x : F) : align b (align b x)=x := by
  cases b
  · rfl
  exact mirror_cube x

theorem align_dot (b : Bool) (x y : F) : dot (align b x) (align b y)=dot x y := by
  cases b
  · rfl
  exact mirror_dot x y

theorem align_fixed (b : Bool) (x : F) (p : x 1=0) : align b x=x := by
  cases b
  · rfl
  exact mirror_fixed x p

include em in
theorem orient (h : Axis T) : ∃ b, ∀ x, align b (T x)=turn (align b x) := by
  rcases (h.orbit em).2.2.2 with a|a
  · exact ⟨false,h.oriented em a⟩
  have sign : mirror (T (mirror ex)) 1=sn := by
    rw [mirror_fixed ex rfl]
    change -(T ex 1)=sn
    rw [a,neg_neg]
  refine ⟨true,fun x => ?_⟩
  have q := h.reflected.oriented em sign (mirror x)
  rw [mirror_cube] at q
  exact q

end PHI1Paper.CyclicEight
