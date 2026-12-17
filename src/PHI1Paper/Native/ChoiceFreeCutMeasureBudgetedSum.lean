module

public import PHI1Paper.Native.ChoiceFreeCutLocatedPositiveSeries
@[expose] public section

/-! # Countable sums of finite cut measures with a located budget -/

namespace PhiMeans.ChoiceFree

open BracketedReal Set

set_option autoImplicit false

local notation "C" => CutReal

private local instance : IsOrderedRing C := FiniteMeasurablePartition.cutOrderedRing

/-- The sum of finitely many increasing row suprema is the supremum of
finite rectangles with a common column bound. No row modulus is needed. -/
theorem isLUB_partialSum_rows (a : ℕ → ℕ → C) (r : ℕ → C)
    (hMono : ∀ i, Monotone (a i)) (hLUB : ∀ i, IsLUB (range (a i)) (r i)) (m : ℕ) :
    IsLUB (range (fun n => partialSum (fun i => a i n) m)) (partialSum r m) := by
  constructor
  · rintro _ ⟨n,rfl⟩
    exact CutPositiveSeries.partialSum_le_of_pointwise (fun i => (hLUB i).1 ⟨n,rfl⟩) m
  · intro b hb
    induction m generalizing b with
    | zero => exact hb ⟨0,rfl⟩
    | succ m ih =>
      change partialSum r m + r m ≤ b
      rw [_root_.add_comm]
      apply le_sub_iff_add_le.mp
      apply (hLUB m).2
      rintro _ ⟨n,rfl⟩
      apply le_sub_iff_add_le.mpr
      rw [_root_.add_comm]
      apply le_sub_iff_add_le.mp
      apply ih
      rintro _ ⟨l,rfl⟩
      apply le_sub_iff_add_le.mpr
      have hm := CutPositiveSeries.partialSum_le_of_pointwise (fun i => hMono i (le_max_left l n)) m
      exact (BracketedReal.add_le_add hm (hMono m (le_max_right l n))).trans
        (hb ⟨max l n,rfl⟩)

namespace CutMeasure

variable {X : Type*} [MeasurableSpace X]

/-- The located series of local contributions to one event. The single
mass budget supplies the cutoffs for every event. -/
def budgetedEventSeries (W : CutPositiveSeries) (μ : ℕ → CutMeasure X)
    (hBound : ∀ i E hE, (μ i).value E hE ≤ W.term i) (E : Set X) (hE : MeasurableSet E) :
    CutPositiveSeries :=
  W.dominated (fun i => (μ i).value E hE) (fun i => (μ i).nonnegative E hE) (fun i => hBound i E hE)

theorem budgetedEventSeries_sum_eq_zero_iff (W : CutPositiveSeries) (μ : ℕ → CutMeasure X)
    (hBound : ∀ i E hE, (μ i).value E hE ≤ W.term i) (E : Set X) (hE : MeasurableSet E) :
    (budgetedEventSeries W μ hBound E hE).sum = 0 ↔ ∀ i, (μ i).value E hE = 0 := by
  let S := budgetedEventSeries W μ hBound E hE
  constructor
  · intro h i
    apply BracketedReal.le_antisymm _ ((μ i).nonnegative E hE)
    have hp : (μ i).value E hE ≤ partialSum S.term (i + 1) := by
      change S.term i ≤ partialSum S.term i + S.term i
      exact le_add_of_nonneg_left (S.prefix_mono (Nat.zero_le i))
    exact hp.trans ((S.prefix_le_sum _).trans_eq h)
  · intro h
    apply BracketedReal.le_antisymm _ S.sum_nonnegative
    apply S.sum_le_of_prefix_bound
    have hz : S.term = fun _ => 0 := funext h
    rw [hz]
    intro n
    induction n with
    | zero => exact le_rfl
    | succ n ih => rw [partialSum, _root_.add_zero]; exact ih

/-- A countable family of finite measures combines into a measure under
one located nonnegative budget series. Countable additivity follows by
exchanging the two rectangular suprema. -/
def budgetedSum (W : CutPositiveSeries) (μ : ℕ → CutMeasure X)
    (hBound : ∀ i E hE, (μ i).value E hE ≤ W.term i) : CutMeasure X where
  value E hE := (budgetedEventSeries W μ hBound E hE).sum
  value_empty := (budgetedEventSeries_sum_eq_zero_iff W μ hBound _ _).mpr (fun i => (μ i).value_empty)
  nonnegative E hE := (budgetedEventSeries W μ hBound E hE).sum_nonnegative
  countablyAdditive E hD hE := by
    let U := ⋃ j, E j
    let hU := MeasurableSpace.measurableSet_iUnion _ E hE
    let a (i j : ℕ) := (μ i).value (E j) (hE j)
    let r (i : ℕ) := (μ i).value U hU
    let R := budgetedEventSeries W μ hBound U hU
    let T (j : ℕ) := budgetedEventSeries W μ hBound (E j) (hE j)
    have hRows (i : ℕ) : IsLUB (range (partialSum (a i))) (r i) := (μ i).countablyAdditive E hD hE
    let P (n : ℕ) : CutPositiveSeries := R.dominated (fun i => partialSum (a i) n)
      (fun i => CutPositiveSeries.partialSum_mono_of_nonnegative
        (fun j => (μ i).nonnegative (E j) (hE j)) (Nat.zero_le n))
      (fun i => (hRows i).1 (Set.mem_range_self n))
    have hPrefix (n : ℕ) : (P n).sum = partialSum (fun j => (T j).sum) n := by
      induction n with
      | zero =>
        apply BracketedReal.le_antisymm _ (P 0).sum_nonnegative
        apply (P 0).sum_le_of_prefix_bound
        intro m
        change partialSum (fun _ => (0 : C)) m ≤ 0
        induction m with
        | zero => exact le_rfl
        | succ m ih => rw [partialSum, _root_.add_zero]; exact ih
      | succ n ih =>
        rw [partialSum, ← ih]
        exact (CutPositiveSeries.add_sums_eq_of_terms (S := P n) (T := T n) (V := P (n+1))
          (fun _ => rfl)).symm
    change IsLUB (range (partialSum (fun j => (T j).sum))) R.sum
    constructor
    · rintro _ ⟨n,rfl⟩
      rw [← hPrefix]
      exact (P n).sum_le_of_prefix_bound (fun m =>
        (CutPositiveSeries.partialSum_le_of_pointwise (fun i => (hRows i).1 (Set.mem_range_self n)) m).trans
          (R.prefix_le_sum m))
    · intro b hb
      apply R.sum_le_of_prefix_bound
      intro m
      exact (isLUB_partialSum_rows (fun i => partialSum (a i)) r
        (fun i => CutPositiveSeries.partialSum_mono_of_nonnegative (fun j => (μ i).nonnegative (E j) (hE j)))
        hRows m).2 (by
          rintro _ ⟨n,rfl⟩
          exact ((P n).prefix_le_sum m).trans ((hPrefix n).le.trans (hb (Set.mem_range_self n))))

/-- The assembled measure vanishes exactly when all contributions vanish. -/
theorem budgetedSum_value_eq_zero_iff (W : CutPositiveSeries) (μ : ℕ → CutMeasure X)
    (hBound : ∀ i E hE, (μ i).value E hE ≤ W.term i) (E : Set X) (hE : MeasurableSet E) :
    (budgetedSum W μ hBound).value E hE = 0 ↔ ∀ i, (μ i).value E hE = 0 :=
  budgetedEventSeries_sum_eq_zero_iff W μ hBound E hE

/-- With the chart total masses as budget terms, the assembled total is
their located series sum. -/
theorem budgetedSum_total (W : CutPositiveSeries) (μ : ℕ → CutMeasure X)
    (hBound : ∀ i E hE, (μ i).value E hE ≤ W.term i)
    (hTotal : ∀ i, (μ i).total = W.term i) : (budgetedSum W μ hBound).total = W.sum :=
  CutPositiveSeries.sum_congr_terms (S := budgetedEventSeries W μ hBound _ measurableSet_univ)
    (T := W) (funext hTotal)

end CutMeasure
end PhiMeans.ChoiceFree
