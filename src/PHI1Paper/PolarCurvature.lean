module
public import PHI1Paper.PolarShape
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
variable (L : C)

/-- The meridian radius multiplied by π and its ordinary first and
second derivatives. The quotient for the curvature remains meaningful
at both poles after the common sine factor has been cancelled. -/
def profile (x : C) := sn x*bend L x
def velocity (x : C) := P*(cs x-L*(3*sn x^2*cs x^2-sn x^4))
def curvatureTop (x : C) := P^2*(1+L*(6*cs x^3-10*sn x^2*cs x))
def acceleration (x : C) := -sn x*curvatureTop L x

theorem derivatives : Jet (profile L) (velocity L) ∧ Jet (velocity L) (acceleration L) := by
  obtain ⟨s,c⟩ := trig_jets
  constructor
  · unfold profile bend
    apply (s.times ((Jet.const 1).minus (((Jet.const L).times (s.power 2)).times c))).rewrite
    intro x
    unfold velocity
    ring
  unfold velocity
  apply ((Jet.const P).times (c.minus ((Jet.const L).times ((((Jet.const 3).times (s.power 2)).times
    (c.power 2)).minus (s.power 4))))).rewrite
  intro x
  unfold acceleration curvatureTop
  ring

theorem endpoints : profile L 0=0 ∧ profile L 1=0 ∧ velocity L 0=P ∧
    velocity L 1= -P ∧ bend L 0=1 ∧ bend L 1=1 ∧
    curvatureTop L 0=P^2*(1+6*L) ∧ curvatureTop L 1=P^2*(1-6*L) := by
  unfold profile velocity bend curvatureTop
  rw [sn_zero,cs_zero,sn_one,cs_one]
  refine ⟨?_,?_,?_,?_,?_,?_,?_,?_⟩ <;> ring

theorem curvature_cancellation (x : C) :
    acceleration L x*bend L x+profile L x*curvatureTop L x=0 := by
  unfold profile acceleration
  ring

include em in
theorem different_poles (p : 0<L) : curvatureTop L 1<curvatureTop L 0 := by
  obtain ⟨_,_,_,_,_,_,a,b⟩ := endpoints L
  rw [a,b]
  have q := CutScalars.product_positive em _ _ pi_pos pi_pos
  have w := CutScalars.product_positive em _ _ (pos (by decide : 0<12)) p
  exact sub_pos.mp ((CutScalars.product_positive em _ _ q w).trans_eq (by ring))

def areaPrim (x : C) := -4*cs x-L*sn x^4

theorem area_derivative : Jet (areaPrim L) (fun t => 4*P*profile L t) := by
  unfold areaPrim
  apply (((Jet.const (-4)).times trig_jets.2).minus
    ((Jet.const L).times (trig_jets.1.power 4))).rewrite
  intro x
  unfold profile bend
  ring

include em in
theorem profile_nonnegative (p : 0≤L) (q : L≤2) (x : C) (k : UnitTime x) :
    0≤profile L x := by
  rcases em (0=x) with a|a
  · rw [←a,(endpoints L).1]
  rcases em (x=1) with b|b
  · rw [b,(endpoints L).2.1]
  have i := lt_of_le_of_ne k.1 a
  have j := lt_of_le_of_ne k.2 b
  exact mul_nonneg (sn_positive em i j).le (bend_positive em p q i j).le

end Polar
end PhiMeans.ChoiceFree.PHI1.Hausdorff
