module
public import PHI1Paper.EightSystem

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

abbrev K := Quartic.B
abbrev Triple := K × K × K
def ev (p : K) := Quartic.val three p
def times := Quartic.mul 3
def plus := Quartic.add
def minus := Quartic.sub
def num (z : Int) : K := (z,0)
def surd : K := (0,1)

theorem ev_add (a b : K) : ev (plus a b)=ev a+ev b := Quartic.va _ _ _
theorem ev_sub (a b : K) : ev (minus a b)=ev a-ev b := Quartic.vs _ _ _
theorem ev_mul (a b : K) : ev (times a b)=ev a*ev b := by
  simp only [ev,times,Quartic.val,Quartic.mul,Int.cast_add,Int.cast_mul,Int.cast_ofNat]
  calc
    _ = a.1*b.1+three^2*a.2*b.2+three*(a.1*b.2+a.2*b.1) := by rw [sq3]
    _ = _ := by ring

theorem ev_num (n : Int) : ev (num n)=(n:C) := by simp [ev,num,Quartic.val]
theorem ev_surd : ev surd=three := by simp [ev,surd,Quartic.val]

def unpack (u : Triple) : F := ![ev u.1,ev u.2.1,ev u.2.2]
def product (u v : Triple) : K := plus (times u.1 v.1)
  (plus (times u.2.1 v.2.1) (times u.2.2 v.2.2))

theorem ev_prod (u v : Triple) : ev (product u v)=dot (unpack u) (unpack v) := by
  rw [product,ev_add,ev_add,ev_mul,ev_mul,ev_mul,dot3,add_zero]
  rfl

def rotates (u v : Triple) : Prop :=
  plus v.1 v.1=minus (minus (num 0) u.1) (times surd u.2.1) ∧
  plus v.2.1 v.2.1=minus (times surd u.1) u.2.1 ∧ v.2.2=u.2.2
instance (u v : Triple) : Decidable (rotates u v) := by unfold rotates; infer_instance

theorem rotates_ok (u v : Triple) (h : rotates u v) : unpack v=turn (unpack u) := by
  obtain ⟨a,b,c⟩ := h
  have p := congrArg ev a
  have q := congrArg ev b
  rw [ev_add,ev_sub,ev_sub,ev_num,Int.cast_zero,ev_mul,ev_surd] at p
  rw [ev_add,ev_sub,ev_mul,ev_surd] at q
  funext k
  rcases cases3 k with rfl|rfl|rfl
  · change ev v.1= -hlf*ev u.1-sn*ev u.2.1
    apply nat_left_cancel (by decide : 0<2)
    rw [Nat.cast_ofNat,sn,two_mul,p]
    calc
      _ = (2*hlf)*(0-ev u.1-three*ev u.2.1) := by rw [half2,one_mul]
      _ = _ := by ring
  · change ev v.2.1=sn*ev u.1-hlf*ev u.2.1
    apply nat_left_cancel (by decide : 0<2)
    rw [Nat.cast_ofNat,sn,two_mul,q]
    calc
      _ = (2*hlf)*(three*ev u.1-ev u.2.1) := by rw [half2,one_mul]
      _ = _ := by ring
  exact congrArg ev c

/-- Coordinates in the order of the actual eleven landmarks, multiplied by 30√6.
An integer pair represents its first entry plus √3 times its second. -/

def table (i : Case) : M → Triple := match i.val with
  | 0 => ![((0,0),(0,0),(0,0)), ((12,0),(0,0),(6,0)), ((-6,0),(0,-6),(6,0)), ((-6,2),(6,-2),(-6,-4)), ((-6,0),(0,6),(6,0)), ((6,-4),(0,-2),(-6,-4)), ((0,2),(-6,4),(-6,-4)), ((0,0),(0,0),(30,0)), ((15,5),(15,-5),(0,-10)), ((-15,5),(-15,-5),(0,-10)), ((0,-10),(0,10),(0,-10))]
  | 1 => ![((0,0),(0,0),(0,0)), ((12,0),(0,0),(6,0)), ((-6,0),(0,-6),(6,0)), ((6,-4),(0,2),(-6,-4)), ((-6,0),(0,6),(6,0)), ((-6,2),(-6,2),(-6,-4)), ((0,2),(6,-4),(-6,-4)), ((0,0),(0,0),(30,0)), ((15,5),(-15,5),(0,-10)), ((0,-10),(0,-10),(0,-10)), ((-15,5),(15,5),(0,-10))]
  | 2 => ![((0,0),(0,0),(0,0)), ((12,0),(0,0),(6,0)), ((-6,0),(0,-6),(6,0)), ((12,0),(0,0),(6,0)), ((-6,0),(0,6),(6,0)), ((-6,0),(0,6),(6,0)), ((-6,0),(0,-6),(6,0)), ((0,0),(0,0),(30,0)), ((15,0),(0,15),(0,0)), ((15,0),(0,-15),(0,0)), ((-30,0),(0,0),(0,0))]
  | 3 => ![((0,0),(0,0),(0,0)), ((12,0),(0,0),(6,0)), ((-6,0),(0,-6),(6,0)), ((-6,0),(0,-6),(6,0)), ((-6,0),(0,6),(6,0)), ((12,0),(0,0),(6,0)), ((-6,0),(0,6),(6,0)), ((0,0),(0,0),(30,0)), ((15,0),(0,-15),(0,0)), ((-30,0),(0,0),(0,0)), ((15,0),(0,15),(0,0))]
  | 4 => ![((0,0),(0,0),(0,0)), ((12,0),(0,0),(6,0)), ((-6,0),(0,-6),(6,0)), ((6,4),(0,2),(-6,4)), ((-6,0),(0,6),(6,0)), ((-6,-2),(6,2),(-6,4)), ((0,-2),(-6,-4),(-6,4)), ((0,0),(0,0),(30,0)), ((15,-5),(15,5),(0,10)), ((0,10),(0,-10),(0,10)), ((-15,-5),(-15,5),(0,10))]
  | 5 => ![((0,0),(0,0),(0,0)), ((12,0),(0,0),(6,0)), ((-6,0),(0,-6),(6,0)), ((-6,-2),(-6,-2),(-6,4)), ((-6,0),(0,6),(6,0)), ((6,4),(0,-2),(-6,4)), ((0,-2),(6,4),(-6,4)), ((0,0),(0,0),(30,0)), ((15,-5),(-15,-5),(0,10)), ((-15,-5),(15,-5),(0,10)), ((0,10),(0,10),(0,10))]
  | 6 => ![((0,0),(0,0),(0,0)), ((12,0),(0,0),(6,0)), ((-6,0),(0,-6),(6,0)), ((-6,0),(0,-6),(6,0)), ((-6,0),(0,6),(6,0)), ((12,0),(0,0),(6,0)), ((-6,0),(0,6),(6,0)), ((0,0),(0,0),(30,0)), ((0,0),(0,0),(30,0)), ((0,0),(0,0),(30,0)), ((0,0),(0,0),(30,0))]
  | _ => ![((0,0),(0,0),(0,0)), ((12,0),(0,0),(6,0)), ((-6,0),(0,-6),(6,0)), ((12,0),(0,0),(6,0)), ((-6,0),(0,6),(6,0)), ((-6,0),(0,6),(6,0)), ((-6,0),(0,-6),(6,0)), ((0,0),(0,0),(30,0)), ((0,0),(0,0),(30,0)), ((0,0),(0,0),(30,0)), ((0,0),(0,0),(30,0))]

def point (i : Case) (m : M) := unpack (table i m)

theorem fixed : ∀ i, table i 0=(num 0,num 0,num 0) ∧ table i 1=(num 12,num 0,num 6) ∧
    table i 7=(num 0,num 0,num 30) := by decide +kernel

theorem orbit : ∀ i m, rotates (table i m) (table i (toMarks cycle m)) := by decide +kernel

theorem edge_check : ∀ i, ∀ j k : V, Compat (label j) (label k) →
    product (table i j.succ) (table i k.succ)=num (36 * prescribed j k) := by
  unfold Compat ClusterHeights.Disjoint Member
  decide +kernel

theorem cyclic (i : Case) (m : M) : point i (toMarks cycle m)=turn (point i m) :=
  rotates_ok _ _ (orbit _ _)

theorem edges (i : Case) (j k : V) (h : Compat (label j) (label k)) :
    dot (point i j.succ) (point i k.succ)=36*(prescribed j k:C) := by
  rw [point,point,←ev_prod,edge_check i _ _ h,ev_num,Int.cast_mul,Int.cast_ofNat]

end PHI1Paper.CyclicEight
