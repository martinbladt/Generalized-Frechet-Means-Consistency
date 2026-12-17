module
public import PHI1Paper.PermutationCount
@[expose] public section

namespace PHI1Paper.FourLink
open PhiMeans.ChoiceFree PHI1ACFree MaskAlgebra MaskPermutations ClusterHeights
open ProperTreeCoordinates TreeRayPoints TreeRayCoordinateBridge NormalizedCompletion SourceCentering
set_option autoImplicit false
set_option maxRecDepth 7000
set_option maxHeartbeats 3200000
local notation "C" => CutReal
local notation "L" => Fin 4
local notation "V" => Fin 10
local notation "Z" => Fin 5
local notation "W" => Fin 11

attribute [local instance 4000] smallAll smallSome
open SourceMetric
variable (em : ∀ P : Prop, P ∨ ¬P)
local notation "four" => (by decide : 2≤4)
private local instance (priority := 2500) memD {n : ℕ} (i : Fin n) (A : Mask n) :
    Decidable (Member i A) := inferInstanceAs (Decidable (bit A i=true))

/-- Index zero is the star. The other ten indices follow the order of the article. -/
def mark : W → ProjectiveTree 4 :=
  Fin.cases (star em four) (fun v => clusterPoint em four (clusterIndex (label v) (label_proper v)))

def digits (w : W) (a b : L) : ℕ :=
  if a=b then 0 else
    Fin.cases 5 (fun v => if Member a (label v) ∧ Member b (label v) then 0
      else 30 / denominator (label v)) w

theorem denom_clear : ∀ v, 30 / denominator (label v) * denominator (label v)=30 := by decide

theorem scale_inv {d k m : ℕ} (e : k*d=m) (p : 0<d) :
    (m : C)*natInverse d=(k : C) := by
  rw [←e,Nat.cast_mul,mul_assoc,natInverse_cancel p,mul_one]

theorem digits_spec (w : W) (a b : L) : (30:C)*(mark em w).val a b=(digits w a b : C) := by
  cases w using Fin.cases with
  | zero =>
    change (30:C)*(star em four).val a b=_
    rw [star_matrix,equi,digits]
    by_cases h : a=b
    · rw [if_pos h,if_pos h,mul_zero,Nat.cast_zero]
    rw [if_neg h,if_neg h]
    exact scale_inv (m:=30) (k:=5) (d:=6) rfl (by decide)
  | succ v =>
    change (30:C)*(clusterPoint em four (clusterIndex (label v) (label_proper v))).val a b=_
    rw [clusterPoint_matrix_entry,cluster_clusterIndex,digits,Fin.cases_succ]
    by_cases h : a=b
    · rw [if_pos h,if_pos h,mul_zero,Nat.cast_zero]
    rw [if_neg h,if_neg h]
    by_cases k : Member a (label v) ∧ Member b (label v)
    · rw [if_pos k,if_pos k,mul_zero,Nat.cast_zero]
    rw [if_neg k,if_neg k]
    exact scale_inv (denom_clear v) (denominator_positive (label_proper v))

abbrev Row := ℕ × ℕ × ℕ × ℕ × ℕ × ℕ
def coordinates30 (i : W) : Row := match i.val with
  | 0 => (5,5,5,5,5,5)
  | 1 => (0,6,6,6,6,6)
  | 2 => (6,0,6,6,6,6)
  | 3 => (6,6,0,6,6,6)
  | 4 => (6,6,6,0,6,6)
  | 5 => (6,6,6,6,0,6)
  | 6 => (6,6,6,6,6,0)
  | 7 => (0,0,10,0,10,10)
  | 8 => (0,10,0,10,0,10)
  | 9 => (10,0,0,10,10,0)
  | _ => (10,10,10,0,0,0)


theorem table_a : ∀ i, (digits i 0 1,digits i 0 2,digits i 0 3,digits i 1 2,
    digits i 1 3,digits i 2 3)=coordinates30 i := by decide

def cherry (i : V) := i.val<6
instance cherryDec (i : V) : Decidable (cherry i) := Nat.decLt _ _

/-- All squared distances in units of 1/900. -/
def entry (i j : V) : ℕ :=
  if i=j then 0 else if cherry i ∧ cherry j then 72
  else if ¬cherry i ∧ ¬cherry j then 400
  else if apart i j then 120 else 240
def starCost (v : V) : ℕ := if cherry v then 30 else 150
def cost (w u : W) : ℕ :=
  Fin.cases (Fin.cases 0 starCost u) (fun i => Fin.cases (starCost i) (entry i) u) w

def ns : {n : ℕ} → (Fin n → ℕ) → ℕ
  | 0, _ => 0
  | _+1,f => f 0+ns (fun i => f i.succ)
def sq (x y : ℕ) : ℕ := if x≤y then (y-x)*(y-x) else (x-y)*(x-y)
def total (i j : W) :=
  ns (fun a : L => ns (fun b : L => sq (digits i a b) (digits j a b)))

theorem table_b : ∀ i j, total i j=2*cost i j := by decide
theorem cost_zero : ∀ i j, cost i j=0 ↔ i=j := by decide

theorem sq_cast (x y : ℕ) : (sq x y : C)=((x:C)-y)*(x-y) := by
  unfold sq
  split
  next h => rw [Nat.cast_mul,Nat.cast_sub h];ring
  next h => rw [Nat.cast_mul,Nat.cast_sub (Nat.le_of_not_ge h)]

theorem ns_cast {n : ℕ} (f : Fin n → ℕ) : (ns f : C)=finSum (fun i => (f i:C)) := by
  induction n with
  | zero => exact Nat.cast_zero
  | succ n ih =>
    rw [ns,Nat.cast_add,ih]
    rfl

theorem scaled_square (i j : W) :
    (900:C)*squaredDistance (mark em i).val (mark em j).val=(cost i j:C) := by
  let d : Matrix C 4 := fun a b => (mark em i).val a b-(mark em j).val a b
  let f : Matrix C 4 := fun a b => (30:C)*d a b
  have t : (total i j:C)=matDot f f := by
    unfold matDot matSum total
    simp only [ns_cast,sq_cast,←digits_spec em,f,d,mul_sub]
  have z : (total i j:C)=(30:C)*(30*matDot d d) := by
    rw [t]
    unfold f
    rw [matDot_mul_left,matDot_mul_right]
  rw [table_b,Nat.cast_mul,Nat.cast_ofNat] at z
  change (900:C)*(natInverse 2*matDot d d)=(cost i j:C)
  calc
    _ = natInverse 2*(30*(30*matDot d d)) := by ring
    _ = _ := by rw [←z,←mul_assoc,inverse_two,one_mul]

theorem cast_nat_inj {a b : ℕ} (h : (a:C)=(b:C)) : a=b := by
  have f {m k : ℕ} (e : (m:C)=(k:C)) (l : m<k) : False := by
    have q := natInverse_cancel (Nat.sub_pos_of_lt l)
    rw [Nat.cast_sub l.le,e,sub_self,zero_mul] at q
    exact CutAtomCompletion.one_positive.ne q
  exact Nat.le_antisymm (Nat.le_of_not_gt (f h.symm)) (Nat.le_of_not_gt (f h))

theorem cost_iff (i j k l : W) : cost i j=cost k l ↔
    distance (mark em i).val (mark em j).val=distance (mark em k).val (mark em l).val := by
  have eq : cost i j=cost k l ↔
      squaredDistance (mark em i).val (mark em j).val=squaredDistance (mark em k).val (mark em l).val := by
    constructor
    · intro h
      apply nat_left_cancel (by decide : 0<900)
      exact (scaled_square em i j).trans (by rw [h,←scaled_square em k l];rfl)
    intro h
    apply cast_nat_inj
    rw [←scaled_square em i j,←scaled_square em k l,h]
  rw [eq,←distance_squared,←distance_squared]
  constructor
  · intro h
    exact le_antisymm
      (BracketedReal.le_of_cutMul_self_le_cutMul_self (distance_nonnegative _ _) h.le)
      (BracketedReal.le_of_cutMul_self_le_cutMul_self (distance_nonnegative _ _) h.ge)
  intro h
  rw [h]

end PHI1Paper.FourLink
