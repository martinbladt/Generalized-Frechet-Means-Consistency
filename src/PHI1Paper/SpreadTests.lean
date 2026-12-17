module
public import PHI1Paper.EventPortion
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

namespace Spread
open PHI1Paper.CutUniqueValue
open PHI1ACFree
set_option maxHeartbeats 2000000
variable (em : ∀ P : Prop, P ∨ ¬P)
variable {X : Type u}

theorem budgetPos (n : ℕ) : HasPositiveLowerBound (rayBudget12.term n) :=
  ofBase_hasPositiveLowerBound (rayAllocation12_pos n)

def factor (n : ℕ) := cutRatio (ofBase (n:Q)) (rayBudget12.term n) (budgetPos n)
theorem factor_nonneg (n : ℕ) : 0≤factor n := by
  apply le_of_cut_mul_le_mul_right (budgetPos n)
  rw [zero_mul,factor,cutRatio_mul_cancel]
  apply ofBase_le_iff.mpr
  induction n with
  | zero => exact le_rfl
  | succ n ih =>
    rw [Nat.cast_succ];exact _root_.add_nonneg ih ConstructiveRational.zero_lt_fraction_one.le

variable [MeasurableSpace X]

/- A single law charging a sequence of exceptional events suffices.
Put a scaled restriction on each event and the unspent mass at o. -/
include em in
theorem event_test (f g : X → C) (hf : ∀ x, 0≤f x) (o : X) (ho : g o=0)
    (transfer : ∀ μ : CutMeasure X, μ.total=1 → HasFiniteValue μ g → HasFiniteValue μ f)
    (ν : CutMeasure X) (E : ℕ → Set X) (e : ∀ n, MeasurableSet (E n))
    (p : ∀ n, HasPositiveLowerBound (ν.value (E n) (e n)))
    (B : ℕ → C) (l : ∀ n, 0≤B n)
    (good : ∀ n, ∀ x∈E n, g x≤B n)
    (bad : ∀ n, ∀ x∈E n, factor n*(1+B n)≤f x) : False := by
  let b := rayBudget12.term
  have pos (n : ℕ) := cutScaleBalance_onePositive.mono (le_add_of_nonneg_right (l n))
  let w (n : ℕ) := cutRatio (b n) (1+B n) (pos n)
  have wp (n : ℕ) : HasPositiveLowerBound (w n) := cutRatio_positive (budgetPos n) (pos n)
  have cancel (n : ℕ) : w n*(1+B n)=b n := cutRatio_mul_cancel _ _ _
  have wb (n : ℕ) : w n≤b n :=
    (mul_one (w n)).symm.le.trans ((cut_mul_le_mul_left (le_add_of_nonneg_right (l n))
      (wp n).nonneg).trans_eq (cancel n))
  let blob (n : ℕ) := portion em ν (E n) (e n) (p n) (w n) (wp n)
  let rest (n : ℕ) : List (CutNonnegativeAtom X) := [(o,⟨b n-w n,sub_nonneg.mpr (wb n)⟩)]
  let row (n : ℕ) := (blob n).addFinite (cutFiniteAtomicMeasure em (rest n))
  have total (n : ℕ) : (row n).total=rayBudget12.term n := by
    have q : (blob n).total=w n := portion_exact em ν _ (e n) (p n) (w n) (wp n)
      univ measurableSet_univ (fun _ _ => trivial)
    change (blob n).total+(cutFiniteAtomicMeasure em (rest n)).total=b n
    rw [q,cutFiniteAtomicMeasure_total]
    change w n+(b n-w n+0)=b n;ring
  have bd (n : ℕ) (A : Set X) (h : MeasurableSet A) :
      (row n).value A h≤rayBudget12.term n := by
    rw [←total n]
    exact CutMeasure.value_le_subset_of_em em _ h measurableSet_univ (fun _ _ => trivial)
  let μ := CutMeasure.budgetedSum rayBudget12 row bd
  have mass : μ.total=1 := (CutMeasure.budgetedSum_total _ _ _ total).trans rayBudget12_sum
  have finite : HasFiniteValue μ g := by
    apply hasFiniteValue_budgetedSum_of_prefix rayBudget12 row bd (B:=1)
    intro N s hs
    rw [s.integral_seriesPrefix,←rayBudget12_sum]
    refine BracketedReal.le_trans ?_ (rayBudget12.prefix_le_sum N)
    apply CutPositiveSeries.partialSum_le_of_pointwise
    intro n
    have main : s.integral (blob n)≤B n*w n :=
      portion_bound em ν _ (e n) (p n) _ (wp n) _ _ (fun x h => (hs x).2.trans (good n x h))
    have endpt := cutFiniteAtomicExpectation_mono (rest n) (fun y => (hs y).2)
    unfold row;rw [s.integral_addFinite,s.integral_cutFiniteAtomicMeasure]
    apply (BracketedReal.add_le_add main endpt).trans
    change B n*w n+((b n-w n)*g o+0)≤b n
    rw [ho,mul_zero,_root_.add_zero,_root_.add_zero,mul_comm (B n)]
    exact (cut_mul_le_mul_left (le_add_of_nonneg_left cutScaleBalance_onePositive.nonneg)
      (wp n).nonneg).trans_eq (cancel n)
  obtain ⟨M,hM⟩ := transfer μ mass finite
  obtain ⟨r,_,hMr⟩ := UniformSimpleApproximation.exists_pos_ofBase_ge M
  obtain ⟨n,hn⟩ := Archimedean.arch (r+1) (by decide : (0 : Q) < 1)
  have hrn : r+1≤(n : Q) := by simpa only [nsmul_one] using hn
  let v := factor n*(1+B n)
  have vp := mul_nonneg (factor_nonneg n) (pos n).nonneg
  let s := CutSimpleFunction.relationalIndicator em (E n) (e n) v
  have hs : Minorant f s := by
    intro x
    rcases em (x∈E n) with h|h
    · rw [show s.toFun x=v from CutSimpleFunction.relationalIndicator_mem em _ _ _ h]
      exact ⟨vp,bad n x h⟩
    rw [show s.toFun x=0 from CutSimpleFunction.relationalIndicator_not_mem em _ _ _ h]
    exact ⟨le_rfl,hf x⟩
  have compare : s.integral (row n)≤s.integral μ := by
    have H := s.integral_seriesPrefix_le_budgetedSum rayBudget12 row bd (fun y => (hs y).1) (n+1)
    rw [s.integral_seriesPrefix,partialSum] at H
    have h0 := CutPositiveSeries.partialSum_mono_of_nonnegative
      (fun i => s.integral_nonnegative12 (row i) (fun y => (hs y).1)) (Nat.zero_le n)
    exact (le_add_of_nonneg_left h0).trans H
  have lower : ofBase (n:Q)≤s.integral (row n) := by
    have main : s.integral (blob n)=v*w n := by
      unfold s;rw [CutSimpleFunction.relationalIndicator_integral,
        show (blob n).value (E n) (e n)=w n from
          portion_exact em ν _ (e n) _ _ (wp n) _ _ (fun _ h => h)]
    unfold row;rw [s.integral_addFinite,main]
    have eq : v*w n=ofBase (n:Q) := by
      rw [show v*w n=factor n*(w n*(1+B n)) by unfold v;ring,cancel]
      exact cutRatio_mul_cancel _ _ _
    rw [eq]
    exact le_add_of_nonneg_right (s.integral_nonnegative12 _ (fun x => (hs x).1))
  have hnr : (n : Q)≤r := ofBase_le_iff.mp (lower.trans (compare.trans ((hM s hs).trans hMr)))
  exact (not_le_of_gt (lt_add_of_pos_right r ConstructiveRational.zero_lt_fraction_one)) (hrn.trans hnr)

end Spread

end PhiMeans.ChoiceFree.PHI1
