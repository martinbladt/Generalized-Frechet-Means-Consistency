module
public import PHI1Paper.PolarFTC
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
def sn (t : C) := cutSin (P*t)
def cs (t : C) := cutCos (P*t)
theorem circle (t : C) : sn t^2+cs t^2=1 := cutSin_sq_add_cutCos_sq _
theorem pi_pos : (0:C)<P := (positive_gap (by decide : (0:Q)<3)).trans_le cutPi_bracket.1

theorem trig_remainder :
    Remainder sn (fun t => P*cs t) ∧ Remainder cs (fun t => -P*sn t) := by
  obtain ⟨B,p,_,h⟩ := cutTrig_uniformTaylor_estimate 4 (by decide)
  have u (x : C) (v : UnitTime x) : cutAbs (P*x)≤ofBase (4:Q) := by
    rw [abs_nonneg_eq (mul_nonneg pi_pos.le v.1)]
    exact (mul_le_mul_of_nonneg_left v.2 pi_pos.le).trans ((mul_one _).trans_le
      (cutPi_bracket.2.trans (ofBase_le_iff.mpr (by decide : sineRootUpper≤4))))
  have z (x y : C) (i : 0≤x) (j : x≤y) (k : y≤1) := by
    have e : P*x+P*(y-x)=P*y := by ring
    have a := h (P*x) (P*(y-x)) (u x ⟨i,j.trans k⟩) (e ▸ u y ⟨i.trans j,k⟩)
    rw [e,abs_nonneg_eq (mul_nonneg pi_pos.le (sub_nonneg.mpr j))] at a
    exact a
  have b := mul_nonneg (mul_nonneg pi_pos.le pi_pos.le) (positive_gap p).le
  refine ⟨⟨_,b,?_⟩,⟨_,b,?_⟩⟩
  · intro x y i j k
    unfold sn cs
    rw [show P*cutCos (P*x)*(y-x)=P*(y-x)*cutCos (P*x) by ring]
    exact (z x y i j k).2.trans_eq (by ring)
  intro x y i j k
  unfold sn cs
  rw [show cutCos (P*y)-cutCos (P*x)- -P*cutSin (P*x)*(y-x)=
    cutCos (P*y)-cutCos (P*x)+P*(y-x)*cutSin (P*x) by ring]
  exact (z x y i j k).1.trans_eq (by ring)

theorem bound_of_remainder {f g : C → C} (r : Remainder f g)
    (u : ∀ x, cutAbs (f x)≤1) (v : ∀ x, cutAbs (g x)≤P) : BoundedSlope f := by
  obtain ⟨A,a,h⟩ := r
  have b := BracketedReal.add_nonneg a pi_pos.le
  refine ⟨_,BracketedReal.add_nonneg one b,fun x _ => (u x).trans (le_add_of_nonneg_right b),?_⟩
  intro x y i j k
  have q := sub_nonneg.mpr j
  have l : y-x≤1 := calc_le (join k i) (by ring)
  have m : (y-x)^2≤y-x := by
    rw [pow_two]
    exact (mul_le_mul_of_nonneg_left l q).trans_eq (mul_one _)
  have d := (h x y i j k).trans (mul_le_mul_of_nonneg_left m a)
  have e := abmul (v x) (abs_nonneg_eq q).le
  have w := double d e
  rw [sub_add_cancel] at w
  exact w.trans (calc_le q (by ring))

theorem trig_jets :
    Jet sn (fun t => P*cs t) ∧ Jet cs (fun t => -P*sn t) := by
  obtain ⟨r,s⟩ := trig_remainder
  have x := bound_of_remainder r (fun _ => cutAbs_cutSin_le_one _)
    (fun _ => (abmul (abs_nonneg_eq pi_pos.le).le (cutAbs_cutCos_le_one _)).trans_eq (mul_one _))
  have y := bound_of_remainder s (fun _ => cutAbs_cutCos_le_one _)
    (fun _ => (abmul ((cutAbs_neg _).trans (abs_nonneg_eq pi_pos.le)).le
      (cutAbs_cutSin_le_one _)).trans_eq (mul_one _))
  exact ⟨⟨x,(BoundedSlope.const _).mul y,r⟩,⟨y,(BoundedSlope.const _).mul x,s⟩⟩

theorem sn_zero : sn 0=0 := by rw [sn,mul_zero,cutSin_zero]
theorem cs_zero : cs 0=1 := by rw [cs,mul_zero,cutCos_zero]
theorem sn_one : sn 1=0 := by rw [sn,mul_one,cutSin_cutPi]
theorem cs_one : cs 1= -1 := by rw [cs,mul_one,cutCos_cutPi]

include em in
theorem sn_positive {x : C} (i : 0<x) (j : x<1) : 0<sn x := by
  obtain ⟨r,p,h⟩ := cutSin_cutPi_mul_positive (CutScalars.positive_lower_of_pos em i)
    (CutScalars.positive_lower_of_pos em (sub_pos.mpr j))
  exact (positive_gap p).trans_le (ofBase_le_of_lower h)

end Polar
end PhiMeans.ChoiceFree.PHI1.Hausdorff
