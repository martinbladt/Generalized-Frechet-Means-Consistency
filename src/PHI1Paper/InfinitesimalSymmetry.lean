module
public import PHI1Paper.IsolatedSymmetries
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

open CutEuclidean
variable {n : ℕ} {p : X} {f : Tangent n → X}

/-- A distance form of the differential at the fixed point. Only the
lower estimate along pairs of tangent rays is needed. -/
def ReversingDerivative (d : DistanceData C X) (f : Tangent n → X) (R : X ≃ X) :=
  ∀ u v, ∀ ε : Q, 0<ε → ∃ t : C, 0<t ∧ t≤1 ∧
    t*norm (v+u) ≤ d.dist (R (f (t • u))) (f (t • v)) + t*ofBase ε

include em in
theorem ReversingDerivative.rays {R : X ≃ X} (m : ReversingDerivative d f R)
    {u v : Tangent n} (same : ∀ t : C, 0<t → t≤1 → R (f (t • u))=f (t • v)) :
    v= -u := by
  apply eq_neg_of_add_eq_zero_left
  apply (norm_eq_zero_iff _).mp
  apply BracketedReal.le_antisymm
  · apply close_le em CutAtomCompletion.one_positive
    intro ε s
    obtain ⟨t,a,b,l⟩ := m u v ε s
    rw [same _ a b,(d.eq_zero_iff _ _).mpr rfl,_root_.zero_add] at l
    obtain ⟨k,pk,w⟩ := divide_pos em a CutAtomCompletion.one_positive
    have e := mul_le_mul_of_nonneg_right l pk.le
    rw [_root_.mul_comm t,_root_.mul_comm t,_root_.mul_assoc,_root_.mul_assoc,w,mul_one,mul_one] at e
    simpa only [_root_.zero_add,one_mul] using e
  · rw [←rad_eq]
    exact (euclid n).nonnegative _ _

include em in
theorem exact_chord (h : NormalData d z f) {u : Tangent n} (e : d.dist z (f u)=norm u)
    {t : C} (pt : 0<t) (lt : t≤1) :
    Between d z (f (t • u)) (f u) ∧ d.dist (f (t • u)) (f u)=(1-t)*norm u := by
  have a := h.short em (t • u)
  rw [scaled_norm pt.le] at a
  have b := h.arc em u t 1 pt.le lt
  rw [unitScale] at b
  have l := d.triangle z (f (t • u)) (f u)
  have c : t*norm u+(1-t)*norm u=d.dist z (f u) := by rw [e]; ring
  refine ⟨BracketedReal.le_antisymm l ((BracketedReal.add_le_add a b).trans_eq c),
    BracketedReal.le_antisymm b ?_⟩
  exact le_of_add_le_add_left (c.le.trans (l.trans (BracketedReal.add_le_add a le_rfl)))

/-- The extra piece beyond x makes each position on the segment unique. -/
theorem chord_unique (nb : Nonbranching d) (zx : Between d z x y) (pos : 0<d.dist x y)
    (a' : Between d z a x) (b' : Between d z b x) (e : d.dist a x=d.dist b x) :
    a=b :=
  nb a b x y pos e (zx.pre a').2 (zx.pre b').2

theorem Between.map {R : X ≃ X} (i : ∀ a b, d.dist (R a) (R b)=d.dist a b)
    (g : Between d z x y) : Between d (R z) (R x) (R y) := by
  unfold Between
  rw [i,i,i]
  exact g

include em in
theorem transported_lift (nb : Nonbranching d) (h : NormalData d z f)
    {R : X ≃ X} (i : ∀ a b, d.dist (R a) (R b)=d.dist a b) (fix : R z=z)
    (m : ReversingDerivative d f R)
    (zx : Between d z x y) (pos : 0<d.dist x y) {u v : Tangent n}
    (a' : f u=x) (b' : f v=R x) (e : norm u=d.dist z x) (l : norm v=d.dist z (R x)) :
    v= -u := by
  have j := i z x
  rw [fix] at j
  apply m.rays em
  intro t pt lt
  obtain ⟨A,B⟩ := exact_chord em h (u:=u) (by rw [a',e]) pt lt
  obtain ⟨G,H⟩ := exact_chord em h (u:=v) (by rw [b',l]) pt lt
  rw [a'] at A B
  rw [b'] at G H
  have I := A.map i
  have J := zx.map i
  rw [fix] at I J
  exact chord_unique nb J (pos.trans_eq (i _ _).symm) I G (by rw [i,B,H,l,j,e])

end PhiMeans.ChoiceFree.PHI1.Hausdorff
