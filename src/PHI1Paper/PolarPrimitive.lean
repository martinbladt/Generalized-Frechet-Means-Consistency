module
public import PHI1Paper.PolarTrig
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

/-- The deformation parameter is L. Keeping a common positive factor
4800π² in both integrands gives polynomial coefficient calculations. -/
def bend (x : C) := 1-L*sn x^2*cs x
def tilt (x : C) := 8+3*cs x
def density (x : C) := 600*P^2*sn x*tilt x*bend L x
def balance (x : C) := (1-2*x)*density L x

def prim (x : C) :=
  (-4800)*cs x+(2400*L-900)*cs x^2+600*L*cs x^3-1200*L*cs x^4-360*L*cs x^5

def aux (x : C) := sn x*((-4800+208*L)+(750*L-450)*cs x+
    104*L*cs x^2-300*L*cs x^3-72*L*cs x^4)

def momentPrim (x : C) := (1-2*x)*(P*prim L x)+
  2*(aux L x+P*(750*L-450)*x)

theorem prim_d : Jet (fun x => P*prim L x) (density L) := by
  have c := trig_jets.2
  unfold prim
  apply ((Jet.const P).times ((((((Jet.const (-4800)).times c).plus
    ((Jet.const (2400*L-900)).times (c.power 2))).plus
    ((Jet.const (600*L)).times (c.power 3))).minus
    ((Jet.const (1200*L)).times (c.power 4))).minus
    ((Jet.const (360*L)).times (c.power 5)))).rewrite
  intro x
  have e : sn x^2=1-cs x^2 := eq_sub_of_add_eq (circle x)
  unfold density tilt bend
  rw [e]
  ring

theorem aux_d : Jet (aux L) (fun x => P*(prim L x-(750*L-450))) := by
  have c := trig_jets.2
  unfold aux
  apply (trig_jets.1.times (((((Jet.const (-4800+208*L)).plus
    ((Jet.const (750*L-450)).times c)).plus
    ((Jet.const (104*L)).times (c.power 2))).minus
    ((Jet.const (300*L)).times (c.power 3))).minus
    ((Jet.const (72*L)).times (c.power 4)))).rewrite
  intro x
  unfold prim
  have z : P*(750*L-450+208*L*cs x-900*L*cs x^2-288*L*cs x^3)*
      (sn x^2+cs x^2-1)=0 := by rw [circle,sub_self,mul_zero]
  apply sub_eq_zero.mp
  exact Eq.trans (by ring :
    _ = -(P*(750*L-450+208*L*cs x-900*L*cs x^2-288*L*cs x^3)*(sn x^2+cs x^2-1))) (by rw [z,neg_zero])

theorem moment_d : Jet (momentPrim L) (balance L) := by
  have t := Jet.time
  have g := (Jet.const 1).minus ((Jet.const 2).times t)
  have h := (aux_d L).plus ((Jet.const (P*(750*L-450))).times t)
  unfold momentPrim
  apply ((g.times (prim_d L)).plus ((Jet.const 2).times h)).rewrite
  intro x
  unfold balance
  ring

include em in
theorem weighted_integrals :
    Darboux (density L) (480*P*(20-L)) ∧ Darboux (balance L) (900*P*(1-L)) := by
  have a := (prim_d L).integral em
  have b := (moment_d L).integral em
  have i : P*prim L 1-P*prim L 0=480*P*(20-L) := by
    unfold prim
    rw [cs_one,cs_zero]
    ring
  have j : momentPrim L 1-momentPrim L 0=900*P*(1-L) := by
    unfold momentPrim aux prim
    rw [cs_one,cs_zero,sn_zero,sn_one]
    ring
  rw [i] at a
  rw [j] at b
  exact ⟨a,b⟩

end Polar
end PhiMeans.ChoiceFree.PHI1.Hausdorff
