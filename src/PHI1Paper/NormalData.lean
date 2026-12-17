module
public import PHI1Paper.LocalSpeed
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

open CutEuclidean PHI1Paper.FiniteCoordinateCompactness
variable {n : ℕ} {p : X} {f : Tangent n → X}

/-- Exponential coordinates on the full tangent space. The isometry of
short radial subarcs is a local condition at each parameter. -/
structure NormalData (d : DistanceData C X) (p : X) (f : Tangent n → X) : Prop where
  base : f 0=p
  chart : ∃ r : C, 0<r ∧ ∀ x, d.dist p x≤r → ∃ v, f v=x ∧ norm v=d.dist p x
  speed : ∀ v, ∀ t : C, 0≤t →
    Locally cutDistanceData (fun s u _ => Speed d (fun a => f (a • v)) (norm v) s u) t
  regular : ∀ v, Locally (euclid n)
    (fun x y L => d.dist (f x) (f y)≤L*(euclid n).dist x y) v

include em in
theorem NormalData.arc (h : NormalData d p f) (v : Tangent n)
    (s t : C) (a : 0≤s) (b : s≤t) :
    d.dist (f (s • v)) (f (t • v))≤(t-s)*norm v :=
  travel em (γ:=fun a => f (a • v)) (h.speed v) s t a b

theorem unitScale (v : Tangent n) : (1:C) • v=v := by
  funext i
  change (1:C)*v i=v i
  rw [one_mul]
theorem zeroScale (v : Tangent n) : (0:C) • v=0 := by
  funext i
  change (0:C)*v i=0
  rw [zero_mul]

include em in
theorem NormalData.short (h : NormalData d p f) (v : Tangent n) :
    d.dist p (f v)≤norm v := by
  have t := h.arc em v 0 1 le_rfl CutAtomCompletion.one_positive.le
  rwa [zeroScale,unitScale,h.base,sub_zero,one_mul] at t

include em in
theorem NormalData.lip (h : NormalData d p f) (R : C) (hr : 0≤R) :
    ∃ L, 0<L ∧ LipBall d f R L := by
  obtain ⟨r,L,a,b,w⟩ := uniform_local (tangent_compact em n 0 R hr)
    (P:=fun x y L => d.dist (f x) (f y)≤L*(euclid n).dist x y)
    (fun x y _ _ u t => t.trans (mul_le_mul_of_nonneg_right u ((euclid n).nonnegative x y)))
    (fun x _ => h.regular x)
  obtain ⟨k,s,g⟩ := divide_pos em (positive_gap a)
    (lt_of_lt_of_le CutAtomCompletion.one_positive (le_add_of_nonneg_left (BracketedReal.add_nonneg hr hr)))
  refine ⟨L+k,add_pos b s,?_⟩
  intro x hx y hy
  have m := (euclid n).nonnegative x y
  rcases cut_le_total_of_em em ((euclid n).dist x y) (ofBase r) with e|e
  · have t : (euclid n).dist 0 x≤R := by rw [(euclid n).symmetric,rad_eq];exact hx
    exact (w x t y e).trans (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right s.le) m)
  calc
    _ ≤ d.dist (f x) p+d.dist p (f y) := d.triangle _ _ _
    _ ≤ R+R := BracketedReal.add_le_add
      ((d.symmetric _ _).trans_le ((h.short em x).trans hx)) ((h.short em y).trans hy)
    _ ≤ R+R+1 := le_add_of_nonneg_right CutAtomCompletion.one_positive.le
    _ = k*ofBase r := by rw [_root_.mul_comm,g]
    _ ≤ _ := mul_le_mul (le_add_of_nonneg_left b.le) e (positive_gap a).le (add_pos b s).le

include em in
theorem NormalData.distance (h : NormalData d p f) (y : X) :
    Scalar (euclid n) (fun v => d.dist (f v) y) := by
  intro x ε pε
  obtain ⟨r,L,pr,pl,u⟩ := h.regular x
  obtain ⟨t,pt,k⟩ := divide_pos em pl (positive_gap pε)
  obtain ⟨s,a,b⟩ := CutScalars.positive_lower_of_pos em pt
  refine ⟨min r s,lt_min pr a,?_⟩
  intro z e
  have m := u x z (((euclid n).eq_zero_iff x x).mpr rfl |>.trans_le (positive_gap pr).le)
    (e.trans (ofBase_le_iff.mpr (min_le_left _ _)))
  have l := (m.trans (mul_le_mul_of_nonneg_left
    (e.trans ((ofBase_le_iff.mpr (min_le_right _ _)).trans (ofBase_le_of_lower b))) pl.le)).trans_eq k
  apply (cutDistanceData_dist_le_iff (positive_gap pε).le).mpr
  exact ⟨(d.triangle (f x) (f z) y).trans (by rw [_root_.add_comm];exact BracketedReal.add_le_add le_rfl l),
    (d.triangle (f z) (f x) y).trans (by rw [_root_.add_comm];exact BracketedReal.add_le_add le_rfl ((d.symmetric _ _).trans_le l))⟩

end PhiMeans.ChoiceFree.PHI1.Hausdorff

