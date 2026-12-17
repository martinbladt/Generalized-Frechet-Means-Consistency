module
public import PHI1Paper.CompleteGeometry
public import PHI1Paper.PositiveExchange
public import Mathlib.Tactic.Module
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



namespace Energy
open CutEuclidean Track LocalFlow LengthConverse
set_option maxHeartbeats 4300000
set_option maxRecDepth 7200
variable {n : ℕ} {p q : X} {r s t u h L R V : C}
local notation "E" => Tangent n

theorem one : (0:C)≤1 := CutAtomCompletion.one_positive.le
theorem natural (j : ℕ) : (0:C) ≤ (j:C) := by
  induction j with
  | zero => rw [Nat.cast_zero]
  | succ j h => rw [Nat.cast_succ];exact BracketedReal.add_nonneg h one

theorem pos {j : ℕ} (h : 0<j) : (0:C)<(j:C) := by
  cases j with
  | zero => exact False.elim (Nat.lt_irrefl _ h)
  | succ i => rw [Nat.cast_succ];exact add_pos_of_nonneg_of_pos (natural i) CutAtomCompletion.one_positive

theorem scale (j : ℕ) {x y : C} (u : x≤y) : (j:C)*x≤(j:C)*y :=
  mul_le_mul_of_nonneg_left u (natural j)

theorem join {a b c d : C} (h : a≤b) (k : c≤d) : a+c ≤ b+d := BracketedReal.add_le_add h k
theorem calc_le {a b c d : C} (h : c≤d) (f : b-a=d-c) : a≤b :=
  sub_nonneg.mp ((sub_nonneg.mpr h).trans_eq f.symm)

include em in
theorem divide_le {j : ℕ} (u : 0<j) {a b c d : C} (h : c≤d) (f : (b-a)*(j:C)=d-c) : a≤b := by
  apply sub_nonneg.mp
  apply le_of_cut_mul_le_mul_right (CutScalars.positive_lower_of_pos em (pos u))
  rw [zero_mul,f]
  exact sub_nonneg.mpr h

theorem subnorm (x y : E) : norm (x-y)≤norm x + norm y := by
  rw [sub_eq_add_neg]
  exact (norm_add_le _ _).trans_eq (by rw [norm_neg])
theorem dsym (x y : E) : norm (x-y)=norm (y-x) := by rw [← neg_sub,norm_neg]
theorem ns (x : E) : norm x ^ 2=normSq x := by rw [pow_two,norm_mul_self]
theorem sq_le {a b : C} (ha : 0≤a) (e : a≤b) : a^2 ≤ b^2 := by
  rw [pow_two,pow_two]
  exact mul_le_mul e e ha (ha.trans e)

theorem norm_sq_le {x : E} {s : C} (e : norm x≤s) : normSq x≤s^2 :=
  (ns _).symm.trans_le (sq_le (norm_nonnegative _) e)

theorem sqsum (x y : E) : normSq (x+y)=normSq x + 2*dot x y + normSq y := by
  unfold normSq
  rw [dot_add,dot_comm x (x+y),dot_add,dot_comm y (x+y),dot_add,dot_comm y x]
  ring

theorem sqdiff (x y : E) : normSq (x-y)=normSq x-2*dot x y+normSq y := by
  unfold normSq
  rw [dot_sub,dot_comm x (x-y),dot_sub,dot_comm y (x-y),dot_sub,dot_comm y x]
  ring

theorem qscale (x : E) (c : C) : normSq (c • x)=c^2*normSq x := by
  unfold normSq
  rw [dot_smul,dot_comm x,dot_smul,pow_two,mul_assoc]

theorem support (x k : E) : 2*dot x k-normSq k≤normSq x := by
  have e := normSq_nonnegative (x-k)
  rw [sqdiff] at e
  exact calc_le e (by ring)

theorem sum_bd (x y : E) : normSq (x+y)≤2*normSq x+2*normSq y := by
  rw [sqsum]
  exact calc_le (support x y) (by ring)

theorem sub_bd (x y : E) : normSq (x-y)≤2*normSq x+2*normSq y := by
  have e := normSq_nonnegative (x+y)
  rw [sqsum] at e
  rw [sqdiff]
  exact calc_le e (by ring)

def mean (x y : E) := cutHalf • (x+y)
def dev (x y : E) := cutHalf • (x-y)

theorem restore (x y : E) : mean x y + dev x y=x := by
  rw [mean,dev,←smul_add,show x+y+(x-y)=x+x by abel]
  funext i
  simp only [Pi.smul_apply,Pi.add_apply,smul_eq_mul,mul_add,cutHalf_mul_add_self]
theorem restore' (x y : E) : mean x y - dev x y=y := by
  rw [mean,dev,←smul_sub,show x+y-(x-y)=y+y by abel]
  funext i
  simp only [Pi.smul_apply,Pi.add_apply,smul_eq_mul,mul_add,cutHalf_mul_add_self]

theorem norm_mean {x y : E} (h : norm x≤r) (k : norm y≤r) : norm (mean x y)≤r := by
  rw [mean,scaled_norm cutHalf_nonnegative]
  exact (mul_le_mul_of_nonneg_left ((norm_add_le x y).trans (join h k)) cutHalf_nonnegative).trans_eq
    (by rw [mul_add,←add_mul,cutHalf_add_self,one_mul])

theorem norm_dev {x y : E} (h : norm x≤r) (k : norm y≤r) : norm (dev x y)≤r := by
  rw [dev,scaled_norm cutHalf_nonnegative]
  exact (mul_le_mul_of_nonneg_left ((subnorm x y).trans (join h k)) cutHalf_nonnegative).trans_eq
    (by rw [mul_add,←add_mul,cutHalf_add_self,one_mul])
theorem norm_dev_dist (x y : E) : norm (dev x y)+norm (dev x y)=norm (x-y) := by
  rw [dev,scaled_norm cutHalf_nonnegative,←add_mul,cutHalf_add_self,one_mul]

def blend (a b : E) (t : C) := (1-t) • a+t • b
theorem blend0 (a b : E) : blend a b 0=a := by unfold blend; module
theorem blend1 (a b : E) : blend a b 1=b := by unfold blend; module
theorem advance (a b : E) (t h : C) :
    blend a b (t+h)=blend a b t+h • (b-a) := by unfold blend; module

theorem norm_blend {x y : E} (a : norm x≤r) (b : norm y≤r) (p : 0≤t) (q : t≤1) :
    norm (blend x y t)≤r := by
  apply (norm_add_le _ _).trans
  rw [scaled_norm (sub_nonneg.mpr q),scaled_norm p]
  exact (join (mul_le_mul_of_nonneg_left a (sub_nonneg.mpr q))
    (mul_le_mul_of_nonneg_left b p)).trans_eq (by ring)

theorem sq_blend {x y : E} (a : normSq x≤R) (b : normSq y≤R) (p : 0≤t) (q : t≤1) :
    normSq (blend x y t)≤R := by
  rw [blend,sqsum,qscale,qscale,dot_smul,dot_comm x,dot_smul,dot_comm y]
  have w := mul_nonneg (mul_nonneg p (sub_nonneg.mpr q)) (normSq_nonnegative (x-y))
  rw [sqdiff] at w
  exact calc_le (join w (join (mul_le_mul_of_nonneg_left a (sub_nonneg.mpr q))
    (mul_le_mul_of_nonneg_left b p))) (by ring)

end Energy
end PhiMeans.ChoiceFree.PHI1.Hausdorff
