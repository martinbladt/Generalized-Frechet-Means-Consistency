module
public import PHI1Paper.EnergyBase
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

/-- A two-channel chord inequality. The target distances r,s use
the comparison endpoints. The original speeds are a,b. -/
theorem channel {a r g f ε h : C}
    (lo : h*h*(g-ε) ≤ (h*a)*(h*a))
    (hi : r*r ≤ h*h*(f+ε)) :
    h*(100*a*r) + h*h*(50*g) ≤ h*h*(100*(a*a)+50*f+100*ε) :=
  calc_le (scale 50 (join (join lo hi) (cutMul_self_nonneg (r-h*a)))) (by ring)

include em in
theorem chord {a b r s f g j l ε h q B : C}
    (p : 0<h)
    (x : h*h*(f-ε) ≤ (h*a)*(h*a))
    (y : h*h*(g-ε) ≤ (h*b)*(h*b))
    (u : r*r ≤ h*h*(j+ε))
    (v : s*s ≤ h*h*(l+ε))
    (w : 50*(j+l) + 180*q ≤ 50*(f+g)+B) :
    100*(a*r+b*s)+180*(h*q) ≤ h*(100*(a*a+b*b)+B+200*ε) := by
  apply le_of_cut_mul_le_mul_right (CutScalars.positive_lower_of_pos em p)
  exact calc_le (join (join (channel x u) (channel y v))
    (mul_le_mul_of_nonneg_left w (cutMul_self_nonneg h))) (by ring)

theorem move_mean (x y v w : E) (h : C) :
    mean (x+h • v) (y+h • w)=mean x y+h • mean v w := by
  unfold mean
  module
theorem move_dev (x y v w : E) (h : C) :
    dev (x+h • v) (y+h • w)=dev x y+h • dev v w := by
  unfold dev
  module

theorem cancel_vec {c : C} (z : C) (e : c*z=1) (x : E) :
    c • (z • x)=x := by rw [smul_smul,e,one_smul]

include em in
theorem step_vector {x y : E} (a : 0<h) (b : norm (y-x)≤h*V) :
    ∃ v, norm v≤V ∧ y=x+h • v := by
  obtain ⟨w,p,t⟩ := divide_pos em a CutAtomCompletion.one_positive
  refine ⟨w • (y-x),?_,by rw [cancel_vec w t];abel⟩
  rw [scaled_norm p.le]
  exact (mul_le_mul_of_nonneg_left b p.le).trans_eq
    (by rw [← _root_.mul_assoc,_root_.mul_comm w h,t,one_mul])

theorem addstep (x c v m : E) (h : C) :
    x+c+h • (v+m)=(x+h • v)+(c+h • m) := by module
theorem substep (x c v m : E) (h : C) :
    x-c+h • (v-m)=(x+h • v)-(c+h • m) := by module

end Energy
end PhiMeans.ChoiceFree.PHI1.Hausdorff
