module
public import PHI1Paper.PolarDerivative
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

variable {f g : C → C} {a b c x y : C}

include em in
theorem small_gain (h : 0≤a) (p : 0<b) :
    ∃ r : Q, 0<r ∧ ∀ t : C, 0≤t → t≤ofBase r → a*t≤b := by
  obtain ⟨δ,d,k⟩ := divide_pos em (add_pos_of_nonneg_of_pos h CutAtomCompletion.one_positive) p
  obtain ⟨r,pr,l⟩ := CutScalars.positive_lower_of_pos em d
  refine ⟨r,pr,?_⟩
  intro t _ ht
  exact (mul_le_mul_of_nonneg_left (ht.trans (ofBase_le_of_lower l)) h).trans
    ((mul_le_mul_of_nonneg_right (le_add_of_nonneg_right one) d.le).trans_eq k)

include em in
theorem BoundedSlope.uniform (j : BoundedSlope g) : UniformSpeed g := by
  obtain ⟨A,p,_,h⟩ := j
  intro ε pe
  obtain ⟨r,u,s⟩ := small_gain em p pe
  refine ⟨r,u,?_⟩
  intro x y i k l m
  have v := (cutAbs_le_iff pe.le).mp ((h _ _ i k l).trans (s _ (sub_nonneg.mpr k) m))
  exact ⟨calc_le v.2 (by ring),calc_le v.1 (by ring)⟩

include em in
theorem Jet.uniform (j : Jet f g) : HasUniformCutDerivativeOnInterval f g 0 1 := by
  obtain ⟨A,p,h⟩ := j.estimate
  intro ε pe
  obtain ⟨r,u,s⟩ := small_gain em p (positive_gap pe)
  refine ⟨r,u,?_⟩
  intro x y i k l m
  have q := sub_nonneg.mpr k
  have e : cutDistanceData.dist y x=y-x := abs_nonneg_eq q
  rw [e] at m ⊢
  exact (h _ _ i k l).trans ((show A*(y-x)^2=A*(y-x)*(y-x) by ring).trans_le
    (mul_le_mul_of_nonneg_right (s _ q m) q))

/-- The increment of a primitive is below every upper sum on
every subinterval, without selecting partitions. -/
theorem increment_bound (d : HasUniformCutDerivativeOnInterval f g 0 1)
    (h : UpperSum g x y a) : f y-f x≤a := by
  induction h with
  | add _ _ i j => exact calc_le (join i j) (by ring)
  | @single s t b p q r m =>
    apply BracketedReal.le_of_forall_le_add_ofBase
    intro ε pe
    obtain ⟨δ,pd,k⟩ := d ε pe
    let P := fun z : Icc s t => f z.val-f s≤(b+ofBase ε)*(z.val-s)
    have init : P ⟨s,le_rfl,q⟩ := by
      change f s-f s≤(b+ofBase ε)*(s-s)
      rw [sub_self,sub_self,mul_zero]
    have step (i j : Icc s t) (ij : i.val≤j.val) (w : j.val-i.val≤ofBase δ) (ih : P i) :
        P j := by
      have e : cutDistanceData.dist j.val i.val=j.val-i.val := abs_nonneg_eq (sub_nonneg.mpr ij)
      have u := k _ _ (p.trans i.property.1) ij (j.property.2.trans r) (e.le.trans w)
      rw [e] at u
      have a := mul_le_mul_of_nonneg_right (m _ i.property.1 i.property.2) (sub_nonneg.mpr ij)
      change f j.val-f s≤(b+ofBase ε)*(j.val-s)
      exact calc_le (join ih (join a ((le_cutAbs _).trans u))) (by ring)
    have c : f t-f s≤(b+ofBase ε)*(t-s) :=
      cut_interval_induction_of_uniform_step (P:=P) q pd init step
    exact calc_le (join c (mul_le_mul_of_nonneg_left (calc_le (join r p) (by ring) : t-s≤1)
      (positive_gap pe).le)) (by ring)

include em in
theorem Jet.integral (j : Jet f g) : Darboux g (f 1-f 0) := by
  obtain ⟨z,h,_⟩ := integrable_speed em (j.derivative.uniform em)
  have d := j.uniform em
  have l : f 1-f 0≤z := by
    apply BracketedReal.le_of_forall_le_add_ofBase
    intro q p
    obtain ⟨a,i,u⟩ := h.2.2.1 _ (positive_gap p)
    exact (increment_bound d i).trans u
  have u : z≤f 1-f 0 := by
    apply BracketedReal.le_of_forall_le_add_ofBase
    intro q p
    obtain ⟨a,i,t⟩ := h.2.2.2 _ (positive_gap p)
    exact calc_le ((increment_bound d.negate i).trans t) (by ring)
  rwa [BracketedReal.le_antisymm l u]

end Polar
end PhiMeans.ChoiceFree.PHI1.Hausdorff
