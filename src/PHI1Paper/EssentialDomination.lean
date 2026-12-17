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

section
variable [MeasurableSpace X]
include em in
theorem exceptional_null (f g : X → C) (hf : ∀ x, 0≤f x) (o : X) (ho : g o=0)
    (transfer : ∀ μ : CutMeasure X, μ.total=1 → HasFiniteValue μ g → HasFiniteValue μ f)
    (ν : CutMeasure X) (e : ∀ n k, MeasurableSet (exceptional f g n (numeral k))) :
    ∃ n, ∀ k, ν.value _ (e n k)=0 := by
  rcases em (∃ n, ∀ k, ν.value _ (e n k)=0) with ok|no
  · exact ok
  let P (n k : ℕ) := ν.value _ (e n k)≠0
  have good (n) : ∃ k, P n k := by
    rcases em (∃ k, P n k) with ok|none
    · exact ok
    apply False.elim
    apply no
    refine ⟨n,fun k => ?_⟩
    rcases em (ν.value _ (e n k)=0) with z|z
    · exact z
    exact (none ⟨k,z⟩).elim
  let Q₀ (n k : ℕ) := P n k ∧ ∀ j<k, ¬P n j
  have hit (n) : ∃! k, Q₀ n k := existsUnique_leastHit em _ (good n)
  let B (n) := imageValue (Q₀ n) (hit n) numeral
  let E (n) := exceptional f g n (B n)
  have both (n) : 0≤B n ∧ ∃ m : MeasurableSet (E n), HasPositiveLowerBound (ν.value _ m) := by
    obtain ⟨k,t,_⟩ := hit n
    unfold E
    rw [show B n=numeral k from imageValue_eq _ _ _ _ t]
    exact ⟨numeral_nonneg k,e n k,hasPositiveLowerBound_of_nonzero_of_em em
      (ν.nonnegative _ (e n k)) t.1⟩
  have m (n) : MeasurableSet (E n) := (both n).2.elim (fun h _ => h)
  have p (n) : HasPositiveLowerBound (ν.value _ (m n)) := (both n).2.elim (fun _ h => h)
  exact (event_test em f g hf o ho transfer ν E m p B (fun n => (both n).1)
    (fun _ _ h => h.1.le) (fun _ _ h => h.2.le)).elim

include em in
theorem essential (f g : X → C) (hf : ∀ x, 0≤f x) (hg : ∀ x, 0≤g x)
    (o : X) (ho : g o=0)
    (transfer : ∀ μ : CutMeasure X, μ.total=1 → HasFiniteValue μ g → HasFiniteValue μ f)
    (ν : CutMeasure X) (e : ∀ n k, MeasurableSet (exceptional f g n (numeral k))) :
    ∃ E : Set X, ∃ m : MeasurableSet E, ν.value E m=0 ∧ BoundOn Eᶜ f g := by
  obtain ⟨n,t⟩ := exceptional_null em f g hf o ho transfer ν e
  let A (k : ℕ) := exceptional f g n (numeral k)
  have nn := factor_nonneg n
  refine ⟨⋃ k, A k,_,MeasureUniqueness.value_iUnion_zero_of_em em ν A (e n) t,
    factor n+factor n,BracketedReal.add_nonneg nn nn,?_⟩
  intro x h
  obtain ⟨k,u,v⟩ := ceiling em (hg x)
  have b : f x≤factor n*(1+numeral k) := by
    rcases cut_le_total_of_em em (f x) (factor n*(1+numeral k)) with b|b
    · exact b
    rcases em (factor n*(1+numeral k)=f x) with j|j
    · exact j.ge
    exact (h (Set.mem_iUnion.mpr ⟨k,u,lt_of_le_of_ne b j⟩)).elim
  apply b.trans
  rw [add_mul,←mul_add (factor n)]
  exact cut_mul_le_mul_left (BracketedReal.add_le_add (le_add_of_nonneg_right (hg x)) v) nn

include em in
theorem outside (ν : CutMeasure X) (L : List X) (F : X → X → C) (f : X → C)
    (hn : ∀ y x, 0≤F y x)
    (each : ∀ y, ∃ E : Set X, ∃ m : MeasurableSet E, ν.value E m=0 ∧ BoundOn Eᶜ f (F y)) :
    ∃ E : Set X, ∃ m : MeasurableSet E, ν.value E m=0 ∧
      ∃ K : C, 0≤K ∧ ∀ y ∈ L, ∀ x ∉ E, f x≤K*(1+F y x) := by
  induction L with
  | nil => exact ⟨∅,MeasurableSet.empty,ν.value_empty,0,le_rfl,fun _ h => (List.not_mem_nil h).elim⟩
  | cons y L ih =>
    obtain ⟨E,e,u,A,hA,ha⟩ := each y
    obtain ⟨D,s,v,B,hB,hb⟩ := ih
    refine ⟨E∪D,measurableSet_union e s,MeasureUniqueness.value_union_zero_of_em em ν e s u v,
      A+B,BracketedReal.add_nonneg hA hB,fun z hz x h => ?_⟩
    have r := BracketedReal.add_nonneg one (hn z x)
    rcases List.mem_cons.mp hz with rfl|hz
    · exact (ha x (fun p => h (Or.inl p))).trans (cut_mul_le_mul_right (le_add_of_nonneg_right hB) r)
    exact (hb z hz x (fun p => h (Or.inr p))).trans (cut_mul_le_mul_right (le_add_of_nonneg_left hA) r)
end

end Annuli

end PhiMeans.ChoiceFree.PHI1
