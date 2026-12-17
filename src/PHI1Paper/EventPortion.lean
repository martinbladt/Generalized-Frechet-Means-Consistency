module
public import PHI1Paper.LengthConverse
public import PHI1Paper.CutUniqueValue
public import PHI1Paper.ProperSupportCore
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

variable [MeasurableSpace X]

theorem scale_sum (c : C) (a : ℕ → C) (n : ℕ) :
    partialSum (fun i => a i*c) n=partialSum a n*c := by
  induction n with
  | zero => rw [partialSum,partialSum,zero_mul]
  | succ n ih => rw [partialSum,partialSum,ih,add_mul]

/-- Divide every event mass by the same positive amount. -/
def divided (μ : CutMeasure X) (c : C) (p : HasPositiveLowerBound c) : CutMeasure X where
  value E hE := cutRatio (μ.value E hE) c p
  value_empty := by
    apply BracketedReal.le_antisymm <;> apply le_of_cut_mul_le_mul_right p <;>
      rw [cutRatio_mul_cancel,μ.value_empty,zero_mul]
  nonnegative E hE := by
    apply le_of_cut_mul_le_mul_right p
    rw [zero_mul,cutRatio_mul_cancel]
    exact μ.nonnegative _ _
  countablyAdditive E hD hE := by
    let a (i : ℕ) := μ.value (E i) (hE i)
    let b (i : ℕ) := cutRatio (a i) c p
    have e (k) : partialSum b k*c=partialSum a k := by
      rw [←scale_sum]
      exact congrArg (fun w : ℕ → C => partialSum w k) (funext fun j => cutRatio_mul_cancel _ _ _)
    have h := μ.countablyAdditive E hD hE
    constructor
    · rintro _ ⟨k,rfl⟩
      apply le_of_cut_mul_le_mul_right p
      rw [cutRatio_mul_cancel,e]
      exact h.1 ⟨k,rfl⟩
    intro w q
    apply le_of_cut_mul_le_mul_right p
    rw [cutRatio_mul_cancel]
    apply h.2
    rintro _ ⟨k,rfl⟩
    exact (e k).symm.le.trans (cut_mul_le_mul_right (q ⟨k,rfl⟩) p.nonneg)

/-- Condition on a positive event and allocate mass w to it. -/
def portion (μ : CutMeasure X) (E : Set X) (e : MeasurableSet E)
    (p : HasPositiveLowerBound (μ.value E e)) (w : C) (u : HasPositiveLowerBound w) :
    CutMeasure X :=
  divided (CutMeasure.restrictEvent em μ E e) (cutRatio (μ.value E e) w u)
    (by
      exact cutRatio_positive p u)

theorem portion_exact (μ : CutMeasure X) (E : Set X) (e : MeasurableSet E)
    (p : HasPositiveLowerBound (μ.value E e)) (w : C) (u : HasPositiveLowerBound w)
    (F : Set X) (f : MeasurableSet F) (h : E ⊆ F) : (portion em μ E e p w u).value F f=w := by
  let c := cutRatio (μ.value E e) w u
  have v : HasPositiveLowerBound c := cutRatio_positive p u
  have eq : F ∩ E=E := Set.ext fun _ => ⟨And.right,fun x => ⟨h x,x⟩⟩
  have g : (CutMeasure.restrictEvent em μ E e).value F f=μ.value E e :=
    μ.value_congr eq _ _
  change cutRatio _ c v=w
  apply BracketedReal.le_antisymm <;> apply le_of_cut_mul_le_mul_right v <;>
    rw [cutRatio_mul_cancel,g,mul_comm w,show c*w=_ from cutRatio_mul_cancel _ _ u]

theorem portion_zero (μ : CutMeasure X) (E : Set X) (e : MeasurableSet E)
    (p : HasPositiveLowerBound (μ.value E e)) (w : C) (u : HasPositiveLowerBound w)
    (F : Set X) (f : MeasurableSet F) (h : ¬∃ x∈F, x∈E) :
    (portion em μ E e p w u).value F f=0 := by
  let c := cutRatio (μ.value E e) w u
  have v : HasPositiveLowerBound c := cutRatio_positive p u
  have eq : F ∩ E=∅ := Set.ext fun x => ⟨fun y => (h ⟨x,y.1,y.2⟩).elim,fun y => y.elim⟩
  have g : (CutMeasure.restrictEvent em μ E e).value F f=0 :=
    (μ.value_congr eq _ _).trans μ.value_empty
  change cutRatio _ c v=0
  exact BracketedReal.le_antisymm (le_of_cut_mul_le_mul_right v (by rw [cutRatio_mul_cancel,g,zero_mul]))
    ((portion em μ E e p w u).nonnegative F f)

theorem portion_bound (μ : CutMeasure X) (E : Set X) (e : MeasurableSet E)
    (p : HasPositiveLowerBound (μ.value E e)) (w : C) (u : HasPositiveLowerBound w)
    (B : C) (s : CutSimpleFunction X) (h : ∀ x∈E, s.toFun x≤B) :
    s.integral (portion em μ E e p w u)≤B*w := by
  let ν := portion em μ E e p w u
  have m : ν.total=w := portion_exact em μ E e p w u univ measurableSet_univ (fun _ _ => trivial)
  refine BracketedReal.le_trans ?_ ((FiniteMeasurablePartition.integral_const ν s.partition B).trans (congrArg (B*·) m)).le
  apply sumFin_le_sumFin
  intro i
  rcases em (∃ x∈s.partition.cell i, x∈E) with ⟨x,b,c⟩|none
  · have l := h x c
    rw [s.represents i x b] at l
    exact cut_mul_le_mul_right l (ν.nonnegative _ _)
  have l : ν.value (s.partition.cell i) (s.partition.measurable_cell i)=0 :=
    portion_zero em μ E e p w u _ _ none
  change s.coeff i*ν.value _ _ ≤ B*ν.value _ _
  rw [l,mul_zero,mul_zero]

end Spread

end PhiMeans.ChoiceFree.PHI1
