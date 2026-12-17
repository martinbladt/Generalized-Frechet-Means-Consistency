module
public import PHI1Paper.AtlasDarboux
public import PHI1Paper.TrigReflection
@[expose] public section

namespace PhiMeans.ChoiceFree.PHI1.Hausdorff
open Set BracketedReal ExtendedCutIntegral
open PHI1ACFree.CompactAnalysis
set_option autoImplicit false
universe u
local notation "C" => CutReal
local notation "Q" => ConstructiveRational

private local instance (priority := 2500) : IsOrderedRing Q :=
  BracketedReal.orderedRingOfStrictLinearOrder
private local instance (priority := 2500) : NoMaxOrder Q :=
  ⟨fun a => ⟨a+1,lt_add_of_pos_right a ConstructiveRational.zero_lt_fraction_one⟩⟩
private local instance (priority := 2500) : AddLeftReflectLE Q where
  le_of_add_le_add_left h := IsOrderedCancelAddMonoid.le_of_add_le_add_left _ _ _ h
private local instance (priority := 2500) : AddRightReflectLE Q where
  le_of_add_le_add_right h := IsOrderedCancelAddMonoid.le_of_add_le_add_right _ _ _ h
private local instance : IsOrderedRing C := FiniteMeasurablePartition.cutOrderedRing
private local instance (priority := 2500) : AddLeftReflectLE C where
  le_of_add_le_add_left {a _ _} h := by
    have H := BracketedReal.add_le_add (le_rfl : -a ≤ -a) h
    simpa only [← _root_.add_assoc, neg_add_cancel, _root_.zero_add] using H
private local instance (priority := 2500) : AddRightReflectLE C where
  le_of_add_le_add_right {a _ _} h := by
    have H := BracketedReal.add_le_add h (le_rfl : -a ≤ -a)
    simpa only [_root_.add_assoc, add_neg_cancel, _root_.add_zero] using H
open PHI1ACFree PHI1Paper.Specialize
set_option maxHeartbeats 1300000
variable (em : ∀ P : Prop, P ∨ ¬P)
variable {X : Type} {d : DistanceData C X} {a b x y z w : X}




namespace Polar
open CoordinateAtlas Energy CutEuclidean Track LocalFlow LengthConverse
set_option maxHeartbeats 4900000
set_option maxRecDepth 8200
variable {n : ℕ} {p q : X} {r s t u h l k δ σ τ ε : C}
local notation "E" => Tangent n

variable {f g h₀ k₀ : C → C} {a b c x y : C}

def BoundedSlope (f : C → C) :=
  ∃ A : C, 0≤A ∧ (∀ x, UnitTime x → cutAbs (f x)≤A) ∧
    ∀ x y, 0≤x → x≤y → y≤1 → cutAbs (f y-f x)≤A*(y-x)

def Remainder (f g : C → C) :=
  ∃ A : C, 0≤A ∧ ∀ x y, 0≤x → x≤y → y≤1 →
    cutAbs (f y-f x-g x*(y-x))≤A*(y-x)^2

structure Jet (f g : C → C) : Prop where
  function : BoundedSlope f
  derivative : BoundedSlope g
  estimate : Remainder f g

theorem abmul {x y a b : C} (h : cutAbs x≤a) (j : cutAbs y≤b) : cutAbs (x*y)≤a*b :=
  (cutAbs_mul_le _ _).trans (mul_le_mul_of_nonnegative
    (cutAbs_nonneg _) (cutAbs_nonneg _) h j)

theorem double {x y a b : C} (h : cutAbs x≤a) (j : cutAbs y≤b) : cutAbs (x+y)≤a+b :=
  (cutAbs_add_le _ _).trans (join h j)

theorem exact_zero : cutAbs (0:C)=0 := abs_nonneg_eq le_rfl

theorem BoundedSlope.const (a : C) : BoundedSlope (fun _ => a) := by
  refine ⟨_,cutAbs_nonneg a,fun _ _ => le_rfl,?_⟩
  intro x y _ h _
  rw [sub_self,exact_zero]
  exact mul_nonneg (cutAbs_nonneg a) (sub_nonneg.mpr h)

theorem BoundedSlope.add (j : BoundedSlope f) (k : BoundedSlope g) :
    BoundedSlope (fun t => f t+g t) := by
  obtain ⟨A,p,v,u⟩ := j
  obtain ⟨B,q,w,l⟩ := k
  refine ⟨_,BracketedReal.add_nonneg p q,fun _ m => double (v _ m) (w _ m),?_⟩
  intro x y i j k
  rw [show f y+g y-(f x+g x)=f y-f x+(g y-g x) by ring,add_mul]
  exact double (u x y i j k) (l x y i j k)

theorem BoundedSlope.mul (j : BoundedSlope f) (k : BoundedSlope g) :
    BoundedSlope (fun t => f t*g t) := by
  obtain ⟨A,p,v,u⟩ := j
  obtain ⟨B,q,w,l⟩ := k
  have r := mul_nonneg p q
  refine ⟨_,BracketedReal.add_nonneg r r,
    fun _ m => (abmul (v _ m) (w _ m)).trans (le_add_of_nonneg_right r),?_⟩
  intro x y i j k
  rw [show f y*g y-f x*g x=(f y-f x)*g y+f x*(g y-g x) by ring]
  exact (double (abmul (u x y i j k) (w y ⟨i.trans j,k⟩))
    (abmul (v x ⟨i,j.trans k⟩) (l x y i j k))).trans_eq (by ring)

theorem Jet.const (a : C) : Jet (fun _ => a) (fun _ => 0) := by
  refine ⟨.const _,.const _,0,le_rfl,?_⟩
  intro x y _ _ _
  rw [sub_self,zero_mul,sub_zero,exact_zero,zero_mul]

theorem Jet.time : Jet (fun t => t) (fun _ => 1) := by
  refine ⟨⟨1,one,fun _ h => (abs_nonneg_eq h.1).trans_le h.2,?_⟩,.const _,0,le_rfl,?_⟩
  · intro x y _ j _
    rw [one_mul,abs_nonneg_eq (sub_nonneg.mpr j)]
  intro x y _ _ _
  rw [one_mul,sub_self,exact_zero,zero_mul]

theorem Jet.plus (j : Jet f g) (k : Jet h₀ k₀) :
    Jet (fun x => f x+h₀ x) (fun x => g x+k₀ x) := by
  obtain ⟨A,p,v⟩ := j.estimate
  obtain ⟨B,q,w⟩ := k.estimate
  refine ⟨j.function.add k.function,j.derivative.add k.derivative,_,BracketedReal.add_nonneg p q,?_⟩
  intro x y i l m
  rw [show f y+h₀ y-(f x+h₀ x)-(g x+k₀ x)*(y-x)=
    f y-f x-g x*(y-x)+(h₀ y-h₀ x-k₀ x*(y-x)) by ring,add_mul]
  exact double (v x y i l m) (w x y i l m)

theorem Jet.times (j : Jet f g) (k : Jet h₀ k₀) :
    Jet (fun x => f x*h₀ x) (fun x => g x*h₀ x+f x*k₀ x) := by
  obtain ⟨A,p,v⟩ := j.estimate
  obtain ⟨B,q,w⟩ := k.estimate
  obtain ⟨U,d,r,l⟩ := j.function
  obtain ⟨V,e,s,t⟩ := k.function
  refine ⟨j.function.mul k.function,(j.derivative.mul k.function).add (j.function.mul k.derivative),
    _,BracketedReal.add_nonneg (BracketedReal.add_nonneg (mul_nonneg p e) (mul_nonneg d q))
    (mul_nonneg d e),?_⟩
  intro x y i a b
  have m : UnitTime x := ⟨i,a.trans b⟩
  rw [show f y*h₀ y-f x*h₀ x-(g x*h₀ x+f x*k₀ x)*(y-x)=
    (f y-f x-g x*(y-x))*h₀ x+f x*(h₀ y-h₀ x-k₀ x*(y-x))+
      (f y-f x)*(h₀ y-h₀ x) by ring]
  exact (double (double (abmul (v x y i a b) (s _ m)) (abmul (r _ m) (w x y i a b)))
    (abmul (l x y i a b) (t x y i a b))).trans_eq (by ring)

theorem Jet.rewrite (j : Jet f g) (e : ∀ t, g t=h₀ t) : Jet f h₀ := (funext e : g=h₀) ▸ j

theorem Jet.minus (j : Jet f g) (k : Jet h₀ k₀) :
    Jet (fun x => f x-h₀ x) (fun x => g x-k₀ x) := by
  have l := (j.plus ((Jet.const (-1)).times k)).rewrite
    (h₀:=fun x => g x-k₀ x) (fun _ => by ring)
  rw [show (fun x => f x+ -1*h₀ x)=(fun x => f x-h₀ x) by funext x;ring] at l
  exact l

theorem Jet.power (j : Jet f g) (m : ℕ) :
    Jet (fun x => f x^m) (fun x => (m:C)*f x^(m-1)*g x) := by
  induction m with
  | zero => simp only [pow_zero,Nat.cast_zero,zero_mul];exact Jet.const _
  | succ m ih =>
    simp only [pow_succ,Nat.cast_succ,Nat.succ_sub_one]
    apply (ih.times j).rewrite
    intro x
    cases m with
    | zero => simp only [Nat.cast_zero,pow_zero];ring
    | succ m => rw [Nat.succ_sub_one,pow_succ];ring

end Polar
end PhiMeans.ChoiceFree.PHI1.Hausdorff
