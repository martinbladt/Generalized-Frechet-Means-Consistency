module
public import PHI1Paper.RadialSupportGrowth
public import PHI1Paper.SupportIntegral
@[expose] public section

namespace PhiMeans.ChoiceFree.PHI1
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

namespace Annuli
open Spread
open PHI1Paper.CutUniqueValue
open PHI1ACFree
set_option maxHeartbeats 2000000
variable (em : ∀ P : Prop, P ∨ ¬P)
variable {X : Type} {d : DistanceData C X}
open Hausdorff PHI1Paper.Specialize

open LengthConverse
variable {p : X} {T : Set X}


variable {a : ℕ → C} {φ : C → C}

structure Spaced (a : ℕ → C) : Prop where
  start : 1≤a 0
  gap : ∀ i, a i+1≤a (i+1)

theorem one : (0:C)≤1 := cutScaleBalance_onePositive.nonneg
theorem two : (0:C)≤2 := by rw [show (2:C)=1+1 by ring];exact BracketedReal.add_nonneg one one

theorem next (i : ℕ) : numeral (i+1)=numeral i+1 := by
  unfold numeral
  rw [Nat.cast_succ,ofBase_add]
  rfl

theorem Spaced.mon (h : Spaced a) {i j : ℕ} (u : i≤j) : a i≤a j := by
  induction u with
  | refl => exact le_rfl
  | step t ih => exact (ih.trans (le_add_of_nonneg_right one)).trans (h.gap _)

theorem Spaced.nonneg (h : Spaced a) (i : ℕ) : 0≤a i :=
  (one.trans h.start).trans (h.mon (Nat.zero_le i))

theorem Spaced.large (h : Spaced a) (i : ℕ) : numeral i≤a i := by
  induction i with
  | zero =>
    rw [numeral,Nat.cast_zero];exact h.nonneg _
  | succ i ih =>
    rw [next]
    exact (BracketedReal.add_le_add ih le_rfl).trans (h.gap _)

include em in
theorem Spaced.above (h : Spaced a) (x : C) : ∃ n, x≤a n := by
  obtain ⟨k,p,c⟩ := ceiling em (posPart_nonneg x)
  exact ⟨k,((le_posPart x).trans p.le).trans (h.large _)⟩

theorem hinge_convex (r : C) : HasNonnegativeCutChordConvexity (fun x => posPart (x-r)) := by
  intro x y t _ _ p u
  have v := sub_nonneg.mpr u
  apply posPart_le_iff.mpr
  refine ⟨?_,BracketedReal.add_nonneg (mul_nonneg v (posPart_nonneg _))
    (mul_nonneg p (posPart_nonneg _))⟩
  exact (show (1-t)*x+t*y-r=(1-t)*(x-r)+t*(y-r) by ring).trans_le
    (BracketedReal.add_le_add (mul_le_mul_of_nonneg_left (le_posPart _) v)
      (mul_le_mul_of_nonneg_left (le_posPart _) p))

theorem inactive {r x : C} (h : x≤r) : posPart (x-r)=0 :=
  BracketedReal.le_antisymm (posPart_le_iff.mpr ⟨sub_nonpos.mpr h,le_rfl⟩) (posPart_nonneg _)

theorem append_hinge (u : AdmissibleLoss φ) {r w : C} (pr : 0≤r) (pw : 0≤w) :
    AdmissibleLoss (fun x => φ x+w*posPart (x-r)) := by
  constructor
  · intro x y t px py pt lt
    apply (BracketedReal.add_le_add (u.convex x y t px py pt lt)
      (mul_le_mul_of_nonneg_left (hinge_convex r x y t px py pt lt) pw)).trans_eq
    ring
  · rw [u.zero,inactive pr,mul_zero,_root_.add_zero]
  · exact fun x hx => BracketedReal.add_nonneg (u.nonnegative x hx) (mul_nonneg pw (posPart_nonneg _))
  intro x y px d
  have a := mul_le_mul_of_nonneg_left (posPart_mono (sub_le_sub (sub_nonneg.mp d.nonneg) (le_rfl : r≤r))) pw
  apply (u.strictlyIncreasing _ _ px d).mono
  apply le_sub_iff_add_le.mpr
  exact (BracketedReal.add_le_add le_rfl (BracketedReal.add_le_add le_rfl a)).trans_eq (by ring)

/-- Each new hinge starts at a prescribed radius. Its slope is large
compared with the entire loss already accumulated at that radius. -/
def slope (f : C → C) (i : ℕ) (r : C) := numeral (i+1)*(1+f r)
def stage (a : ℕ → C) : ℕ → C → C
  | 0 => fun x => x
  | i+1 => fun x => stage a i x+slope (stage a i) i (a i)*posPart (x-a i)

theorem slope_pos (h : Spaced a) (i : ℕ) (u : AdmissibleLoss (stage a i)) :
    0≤slope (stage a i) i (a i) :=
  mul_nonneg (numeral_nonneg _) (BracketedReal.add_nonneg one (u.nonnegative _ (h.nonneg i)))

theorem admissible_stage (h : Spaced a) (i : ℕ) : AdmissibleLoss (stage a i) := by
  induction i with
  | zero => exact ⟨fun _ _ _ _ _ _ _ => le_rfl,rfl,fun _ e => e,fun _ _ _ e => e⟩
  | succ i ih =>
    rw [stage]
    exact append_hinge ih (h.nonneg i) (slope_pos h i ih)

theorem stable (h : Spaced a) {x : C} {i j : ℕ} (p : x≤a i) (q : i≤j) :
    stage a j x=stage a i x := by
  induction q with
  | refl => rfl
  | step l ih => rw [stage];dsimp only;rw [inactive (p.trans (h.mon l)),mul_zero,_root_.add_zero,ih]

def Value (a : ℕ → C) (x v : C) := ∃ i, x≤a i ∧ stage a i x=v
include em in
theorem unique (h : Spaced a) (x : C) : ∃! v, Value a x v := by
  obtain ⟨i,p⟩ := h.above em x
  refine ⟨_,⟨i,p,rfl⟩,?_⟩
  rintro _ ⟨j,q,rfl⟩
  rcases Nat.le_total i j with u|u
  · exact stable h p u
  exact (stable h q u).symm

def ramp (h : Spaced a) (x : C) := ofUnique (Value a x) (unique em h x)

theorem ramp_at (h : Spaced a) {i : ℕ} {x : C} (u : x≤a i) :
    ramp em h x=stage a i x :=
  ofUnique_eq _ _ _ ⟨i,u,rfl⟩

end Annuli

end PhiMeans.ChoiceFree.PHI1
