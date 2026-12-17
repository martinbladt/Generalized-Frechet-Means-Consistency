module
public import PHI1Paper.PolarPrimitive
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

local notation "P" => cutPi
variable {x y L : C}

include em in
theorem cos_decreases (i : 0≤x) (j : x<y) (k : y≤1) : cs y<cs x := by
  let m := cutHalf*(y+x)
  let d := cutHalf*(y-x)
  have v := (half_inside em (sub_pos.mpr j))
  have l : y-x≤1 := calc_le (join k i) (by ring)
  have r : 0<d := v.1
  have q : d<1 := v.2.trans_le l
  have w : m+d=y := by
    unfold m d
    rw [←mul_add,show y+x+(y-x)=y+y by ring,mul_add,cutHalf_mul_add_self]
  have e : m-d=x := by
    unfold m d
    rw [←mul_sub,show y+x-(y-x)=x+x by ring,mul_add,cutHalf_mul_add_self]
  have a : 0<m := lt_of_lt_of_le r (sub_nonneg.mp (e.symm ▸ i : 0≤m-d))
  have b : m<1 := (lt_add_of_pos_right m r).trans_le (w.trans_le k)
  have s := CutScalars.product_positive em _ _ (sn_positive em a b) (sn_positive em r q)
  have g : cs x-cs y=sn m*sn d+sn m*sn d := by
    unfold cs sn
    rw [←e,←w,mul_sub,mul_add,sub_eq_add_neg (P*m) (P*d),cutCos_add,cutCos_add,cutCos_neg,cutSin_neg]
    ring
  exact sub_pos.mp (g.symm ▸ (add_pos_of_pos_of_nonneg s s.le) : 0<cs x-cs y)

include em in
theorem strictly_decreasing : StrictAntiOn tilt (Icc (0:C) 1) := by
  intro x i y k j
  have a := CutScalars.product_positive em _ _ (pos (by decide : 0<3))
    (sub_pos.mpr (cos_decreases em i.1 j k.2))
  exact sub_pos.mp (a.trans_eq (by unfold tilt;ring))

theorem tilt_positive (x : C) : 0<tilt x := by
  have p := (cutAbs_le_iff one).mp (cutAbs_cutCos_le_one (P*x))
  exact (pos (by decide : 0<5)).trans_le (calc_le (scale 3 p.2) (by unfold tilt cs;ring))

include em in
theorem square_pos_weak (x : C) : 0≤x^2 := by
  rcases cut_le_total_of_em em 0 x with h|h
  · rw [pow_two];exact mul_nonneg h h
  exact (mul_nonneg (neg_nonneg.mpr h) (neg_nonneg.mpr h)).trans_eq (by ring)

include em in
theorem bend_positive (p : 0≤L) (q : L≤2) (i : 0<x) (j : x<1) :
    0<bend L x := by
  have s := square_pos_weak em (sn x)
  have b : cs x<1 := (cos_decreases em le_rfl i j.le).trans_eq cs_zero
  unfold bend
  apply sub_pos.mpr
  rcases cut_le_total_of_em em (cs x) 0 with h|h
  · exact ((mul_le_mul_of_nonneg_left h (mul_nonneg p s)).trans_eq (mul_zero _)).trans_lt
      CutAtomCompletion.one_positive
  have r := mul_nonneg (square_pos_weak em (1-2*cs x)) (BracketedReal.add_nonneg one h)
  have z := add_pos_of_nonneg_of_pos r (sub_pos.mpr b)
  have u : 0<(1-2*sn x^2*cs x)+(1-2*sn x^2*cs x) := by
    rw [eq_sub_of_add_eq (circle x)]
    exact z.trans_eq (by ring)
  have v : 0<1-2*sn x^2*cs x := by
    rcases cut_le_total_of_em em (1-2*sn x^2*cs x) 0 with e|e
    · exact (not_le_of_gt u ((join e e).trans_eq (_root_.add_zero _))).elim
    exact lt_of_le_of_ne e (fun g => (not_le_of_gt u (by rw [←g,_root_.add_zero])).elim)
  exact (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right q s) h).trans_lt (sub_pos.mp v)

include em in
theorem density_positive (p : 0≤L) (q : L≤2) (i : 0<x) (j : x<1) :
    0<density L x := by
  have m {a b : C} := CutScalars.product_positive em a b
  have r : 0<P^2 := by rw [pow_two];exact m pi_pos pi_pos
  exact m (m (m (m (pos (by decide : 0<600)) r) (sn_positive em i j))
    (tilt_positive x)) (bend_positive em p q i j)

end Polar
end PhiMeans.ChoiceFree.PHI1.Hausdorff
