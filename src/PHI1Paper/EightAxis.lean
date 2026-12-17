module
public import PHI1Paper.EightSeparation
public import PHI1Paper.TreeAmbientNormalization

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

theorem drop_left {x y z : C} (h : x+y=x+z) : y=z :=
  calc
    _ = x+y-x := by ring
    _ = _ := by rw [h];ring
theorem drop_right {x y z : C} (h : y+x=z+x) : y=z :=
  calc
    _ = y+x-x := by ring
    _ = _ := by rw [h];ring

def ex : F := ![1,0,0]
def ey : F := ![0,1,0]

theorem dot_x (x : F) : dot x ex=x 0 := by
  change x 0*1+(x 1*0+(x 2*0+0))=x 0;ring
theorem dot_y (x : F) : dot x ey=x 1 := by
  change x 0*0+(x 1*1+(x 2*0+0))=x 1;ring

structure Axis (T : F → F) : Prop where
  iso : ∀ x y, dot (T x) (T y)=dot x y
  cube : ∀ x, T (T (T x))=x
  nontrivial : ∃ x, T x ≠ x
  fixed : T pole=pole

variable {T : F → F}

theorem Axis.inj (h : Axis T) : Function.Injective T := by
  intro x y e
  exact (h.cube x).symm.trans ((congrArg (fun z => T (T z)) e).trans (h.cube y))

include em in
theorem Axis.vertical (h : Axis T) (x : F) : T x 2=x 2 := by
  have p := h.iso x pole
  rw [h.fixed] at p
  have k (v : F) : dot v pole=v 2*(six*natInverse 6) := by
    change v 0*0+(v 1*0+(v 2*(six*natInverse 6)+0))=_
    ring
  rw [k,k] at p
  apply sub_eq_zero.mp
  apply cancel_pos em (CutScalars.product_positive em _ _ (root_positive pos6)
    (natInverse_positive (by decide : 0<6)))
  rw [sub_mul];exact sub_eq_zero.mpr p

theorem Axis.back (h : Axis T) (x : F) : dot (T (T x)) x=dot (T x) x := by
  have e := h.iso (T (T x)) x
  rw [h.cube,dot_comm x] at e
  exact e.symm

include em in
theorem Axis.moves (h : Axis T) : T ex≠ex := by
  intro a
  have v (x : F) : T x 0=x 0 := by
    have e := h.iso x ex
    rwa [a,dot_x,dot_x] at e
  have b : T ey=ey := by
    apply h.inj
    funext k
    rcases cases3 k with rfl|rfl|rfl
    · exact v _
    · have u := h.back ey
      rwa [dot_y,dot_y] at u
    exact h.vertical em _
  obtain ⟨x,g⟩ := h.nontrivial
  apply g
  funext k
  rcases cases3 k with rfl|rfl|rfl
  · exact v _
  · have e := h.iso x ey
    rwa [b,dot_y,dot_y] at e
  exact h.vertical em _

include em in
theorem Axis.orbit (h : Axis T) :
    T (T ex) 0=T ex 0 ∧ T (T ex) 1= -(T ex 1) ∧
    T ex 0= -hlf ∧ ((T ex 1)=sn ∨ (T ex 1)= -sn) := by
  have a := h.back ex
  rw [dot_x,dot_x] at a
  have z : T ex 2=0 := h.vertical em ex
  have y : T (T ex) 2=0 := (h.vertical em _).trans z
  have q := h.iso ex ex
  rw [dot_x,dot3,z] at q
  change T ex 0*T ex 0+(T ex 1*T ex 1+(0*0+0))=1 at q
  have b := h.iso (T ex) (T ex)
  rw [dot3,dot3,a,z,y] at b
  have d : T (T ex) 1= -(T ex 1) := by
    have c := drop_left b
    have p : T (T ex) 1 ^ 2 = T ex 1 ^ 2 := by rw [pow_two,pow_two];exact drop_right c
    rcases two_square em p with e|e
    · apply False.elim
      apply h.moves em
      apply h.inj
      funext k
      rcases cases3 k with rfl|rfl|rfl
      · exact a
      · exact e
      exact y.trans z.symm
    exact e
  have v := h.iso (T ex) ex
  rw [dot_x,dot3,a,d,y,z] at v
  have r : T ex 0= -hlf := by
    have c : (T ex 0-1)*(2*T ex 0+1)=0 := by
      calc
        _ = (T ex 0*T ex 0+(T ex 1*T ex 1+(0*0+0))-1)+
            (T ex 0*T ex 0+(-(T ex 1)*T ex 1+(0*0+0))-T ex 0) := by ring
        _ = _ := by rw [q,v];ring
    rcases split_zero em c with p|p
    · have f := sub_eq_zero.mp p
      rw [f,one_mul] at q
      have m : T ex 1*T ex 1=0 := by
        apply drop_left (x:=(1:C))
        simpa only [zero_mul,add_zero] using q
      have g := (split_zero em m).elim id id
      exact (h.moves em (by
        funext k
        rcases cases3 k with rfl|rfl|rfl
        · exact f
        · exact g
        exact z)).elim
    apply nat_left_cancel (by decide : 0<2)
    rw [Nat.cast_ofNat,show (2:C)* -hlf= -(2*hlf) by ring,half2]
    exact (show 2*T ex 0=2*T ex 0+1-1 by ring).trans (by rw [p];ring)
  refine ⟨a,d,r,two_square em ?_⟩
  rw [pow_two,pow_two,sin_sq]
  apply drop_left (x:=hlf*hlf)
  rw [show hlf*hlf+(1-hlf*hlf)=1 by ring]
  rw [r,show -hlf* -hlf=hlf*hlf by ring] at q
  simpa only [zero_mul,add_zero] using q

end PHI1Paper.CyclicEight
