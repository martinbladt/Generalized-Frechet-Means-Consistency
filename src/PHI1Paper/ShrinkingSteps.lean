module
public import PHI1Paper.BadAnnuli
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

variable (h : AdmissibleLoss φ) (no : ¬FiniteGrowthLoss φ) {c : C}
include h in
theorem dilate (u : HasPositiveLowerBound c) : AdmissibleLoss (fun x => φ (x*c)) := by
  constructor
  · intro x y t px py pt lt
    dsimp only
    rw [show ((1-t)*x+t*y)*c=(1-t)*(x*c)+t*(y*c) by ring]
    exact h.convex _ _ _ (mul_nonneg px u.nonneg) (mul_nonneg py u.nonneg) pt lt
  · rw [zero_mul,h.zero]
  · exact fun x p => h.nonnegative _ (mul_nonneg p u.nonneg)
  intro x y p w
  exact h.strictlyIncreasing _ _ (mul_nonneg p u.nonneg)
    (by rw [←sub_mul];exact hasPositiveLowerBound_mul w u)

include em h no in
theorem still_bad (u : HasPositiveLowerBound c) : ¬FiniteGrowthLoss (fun x => φ (x*c)) := by
  rintro ⟨_,G,p,q⟩
  apply no
  refine ⟨h,HasFiniteCutStepGrowth.changeStep h.nonnegative (h.monotone em)
    u one h.positiveAtOne ⟨G,p,fun t ht => ?_⟩⟩
  have v : 0 ≤ cutRatio t c u := by
    apply le_of_cut_mul_le_mul_right u
    rw [zero_mul,cutRatio_mul_cancel]
    exact ht
  have r := q _ v
  dsimp only at r
  rwa [add_mul,one_mul,cutRatio_mul_cancel] at r

def step (i : ℕ) : C := ofBase (natReciprocal i)
theorem step_pos (i : ℕ) : HasPositiveLowerBound (step i) :=
  ofBase_hasPositiveLowerBound (natReciprocal_pos i)

def seek (h : AdmissibleLoss φ) (no : ¬FiniteGrowthLoss φ) (i : ℕ) (r : C) :=
  pick em (dilate h (step_pos i)) (still_bad em h no (step_pos i)) i
    (cutRatio r _ (step_pos i)) * step i

theorem seek_spec (i : ℕ) (r : C) :
    r≤seek em h no i r ∧ numeral i*(1+φ (seek em h no i r)) ≤ φ (seek em h no i r+step i) := by
  obtain ⟨u,v⟩ := picked em (dilate h (step_pos i)) (still_bad em h no (step_pos i)) i
    (cutRatio r _ (step_pos i))
  refine ⟨(cutRatio_mul_cancel r _ (step_pos i)).symm.trans_le
    (cut_mul_le_mul_right ((le_posPart _).trans u) (step_pos i).nonneg),?_⟩
  dsimp only at v
  rw [add_mul,one_mul] at v
  exact v

def sites (h : AdmissibleLoss φ) (no : ¬FiniteGrowthLoss φ) : ℕ → C
  | 0 => seek em h no 0 1
  | i+1 => seek em h no (i+1) (sites h no i+step i+1)

theorem site_spec (i : ℕ) : 1≤sites em h no i ∧
    numeral i*(1+φ (sites em h no i)) ≤ φ (sites em h no i+step i) := by
  induction i with
  | zero =>
    rw [sites]
    exact seek_spec em h no 0 1
  | succ i ih =>
    rw [sites]
    have w := seek_spec em h no (i+1) (sites em h no i+step i+1)
    exact ⟨((ih.1.trans (le_add_of_nonneg_right (step_pos i).nonneg)).trans
      (le_add_of_nonneg_right one)).trans w.1,w.2⟩

theorem spaced_sites : Spaced (fun i => sites em h no i+step i) := by
  constructor
  · exact (site_spec em h no 0).1.trans (le_add_of_nonneg_right (step_pos 0).nonneg)
  intro i
  rw [sites]
  exact (seek_spec em h no (i+1) _).1.trans (le_add_of_nonneg_right (step_pos _).nonneg)

end Annuli

end PhiMeans.ChoiceFree.PHI1
