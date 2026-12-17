module
public import PHI1Paper.RampLoss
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

open SquareIndexing
variable (h : AdmissibleLoss φ) (no : ¬FiniteGrowthLoss φ)
def Bad (φ : C → C) (n : ℕ) (r t : C) : Prop :=
  posPart r ≤ t ∧ numeral n*(1+φ t) ≤ φ (t+1)

include em h no in
theorem bad_code (n : ℕ) (r : C) : ∃ i : ℕ, Bad φ n r (ofBase (rationalAt i)) := by
  have v := h.nonnegative _ (BracketedReal.add_nonneg (posPart_nonneg r) one)
  obtain ⟨m,b,_⟩ := ceiling em v
  let D := numeral n+numeral m
  have nn := numeral_nonneg n
  have nm := numeral_nonneg m
  let w := cutRatio D (φ 1) h.positiveAtOne
  have canc : w * φ 1 = D := cutRatio_mul_cancel _ _ _
  have nw : 0 ≤ w := by
    apply le_of_cut_mul_le_mul_right h.positiveAtOne
    rw [zero_mul,canc]
    exact BracketedReal.add_nonneg nn nm
  obtain ⟨k,hk,lk⟩ := UniformSimpleApproximation.exists_pos_ofBase_ge (numeral n+w)
  have kt : numeral n ≤ ofBase k := (le_add_of_nonneg_right nw).trans lk
  have kd : D ≤ ofBase k * φ 1 := canc.symm.trans_le
    (cut_mul_le_mul_right ((le_add_of_nonneg_left nn).trans lk) h.positiveAtOne.nonneg)
  obtain ⟨t,pt,lt⟩ := unboundedRationalGrowth_of_not_finite em h (fun u => no ⟨h,u⟩) k hk
  rw [ofBase_add,show (ofBase (1:Q):C)=1 from rfl,mul_add] at lt
  have z : 0≤(ofBase t:C) := ofBase_le_iff.mpr pt
  obtain ⟨i,u⟩ := rationalAt_surjective t
  refine ⟨i,?_⟩
  rw [u]
  refine ⟨?_,?_⟩
  · rcases cut_le_total_of_em em (posPart r) (ofBase t) with g|g
    · exact g
    apply False.elim
    apply not_le_of_gt b
    exact ((((le_add_of_nonneg_left nn).trans kd).trans
      (le_add_of_nonneg_right (mul_nonneg (nn.trans kt) (h.nonnegative _ z)))).trans lt).trans
        (h.monotone em _ _ (BracketedReal.add_nonneg z one) (BracketedReal.add_le_add g le_rfl))
  rw [mul_add,mul_one]
  exact (BracketedReal.add_le_add ((le_add_of_nonneg_right nm).trans kd)
    (cut_mul_le_mul_right kt (h.nonnegative _ z))).trans lt

def Least (φ : C → C) (n : ℕ) (r : C) (i : ℕ) :=
  Bad φ n r (ofBase (rationalAt i)) ∧ ∀ j<i, ¬Bad φ n r (ofBase (rationalAt j))

include em h no in
theorem least_bad (n : ℕ) (r : C) : ∃! i, Least φ n r i :=
  existsUnique_leastHit em _ (bad_code em h no n r)

def pick (h : AdmissibleLoss φ) (no : ¬FiniteGrowthLoss φ) (n : ℕ) (r : C) :=
  imageValue (Least φ n r) (least_bad em h no n r) (fun i => ofBase (rationalAt i))

theorem picked (n : ℕ) (r : C) : Bad φ n r (pick em h no n r) := by
  obtain ⟨i,t,_⟩ := least_bad em h no n r
  unfold pick
  rw [imageValue_eq _ _ _ i t]
  exact t.1

def points (h : AdmissibleLoss φ) (no : ¬FiniteGrowthLoss φ) : ℕ → C
  | 0 => pick em h no 0 0
  | i+1 => pick em h no (i+1) (points h no i+1)

theorem points_spec (i : ℕ) :
    0≤points em h no i ∧ numeral i*(1+φ (points em h no i)) ≤ φ (points em h no i+1) := by
  cases i with
  | zero =>
    rw [points]
    exact ⟨(le_posPart 0).trans (picked em h no 0 0).1,(picked em h no 0 0).2⟩
  | succ i =>
    rw [points]
    have w := picked em h no (i+1) (points em h no i+1)
    exact ⟨(posPart_nonneg _).trans w.1,w.2⟩

theorem gaps : Spaced (fun i => points em h no i+1) := by
  constructor
  · exact le_add_of_nonneg_left (points_spec em h no 0).1
  intro i
  rw [points]
  exact BracketedReal.add_le_add ((le_posPart _).trans (picked em h no (i+1) _).1) le_rfl

end Annuli

end PhiMeans.ChoiceFree.PHI1
