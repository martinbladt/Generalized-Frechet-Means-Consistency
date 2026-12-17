module

public import PHI1Paper.RayConverse

@[expose] public section

namespace PhiMeans.ChoiceFree.PHI1
open Set BracketedReal ExtendedCutIntegral
open PHI1ACFree.CompactAnalysis
set_option autoImplicit false
universe u
local notation "C" => CutReal
local notation "Q" => ConstructiveRational
local notation "q" => (ofBase : Q → C)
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

namespace IntegralDomination
variable {X : Type u}

/-- A sequence of singleton predicates witnessing countably many tests
within T. No elimination of unique existence into a data type is required. -/
def Tests (T : Set X) : Prop :=
  ∀ P : ℕ → X → Prop, (∀ n, ∃ x ∈ T, P n x) →
    ∃ S : ℕ → X → Prop, (∀ n, ∃! x, S n x) ∧ ∀ n x, S n x → P n x

theorem tests_range (em : ∀ P : Prop, P ∨ ¬ P) (a : ℕ → X) : Tests (range a) := by
  intro P h
  let first (n j : ℕ) := P n (a j) ∧ ∀ i < j, ¬ P n (a i)
  have firstU (n : ℕ) : ∃! j, first n j := by
    apply existsUnique_leastHit em (fun j => P n (a j))
    obtain ⟨_,⟨i,rfl⟩,hi⟩ := h n
    exact ⟨i,hi⟩
  refine ⟨fun n x => ∃ j, first n j ∧ x = a j, ?_, ?_⟩
  · intro n
    obtain ⟨j,hj,hu⟩ := firstU n
    refine ⟨a j,⟨j,hj,rfl⟩,?_⟩
    rintro x ⟨i,hi,rfl⟩
    exact congrArg a (hu i hi)
  · rintro n x ⟨i,hi,rfl⟩
    exact hi.1

/-- Countable choice restricted to points of one given space. -/
def PointCC (X : Type u) : Prop :=
  ∀ P : ℕ → X → Prop, (∀ n, ∃ x, P n x) → ∃ a : ℕ → X, ∀ n, P n (a n)

theorem tests_univ (hcc : PointCC X) : Tests (univ : Set X) := by
  intro P h
  obtain ⟨a,ha⟩ := hcc P (fun n => by obtain ⟨x,_,hx⟩ := h n; exact ⟨x,hx⟩)
  exact ⟨fun n x => x = a n,fun n => ⟨a n,rfl,fun _ h => h⟩,fun n x h => h.symm ▸ ha n⟩

private theorem onePositive : HasPositiveLowerBound (1 : C) :=
  ofBase_hasPositiveLowerBound ConstructiveRational.zero_lt_fraction_one

private theorem budgetPos (n : ℕ) : HasPositiveLowerBound (rayBudget12.term n) :=
  ofBase_hasPositiveLowerBound (rayAllocation12_pos n)

variable [MeasurableSpace X]

/-- Universal transfer of finiteness forces affine domination on the test
set. The proof constructs one countably additive counterprobability from
the exceptional atoms. Neither function needs a measurability assumption
because the integral is the extended lower integral. -/
theorem bound (em : ∀ P : Prop, P ∨ ¬ P)
    (single : ∀ x : X, MeasurableSet ({x} : Set X))
    (T : Set X) (tests : Tests T) (f g : X → C)
    (hf : ∀ x, 0 ≤ f x) (hg : ∀ x, 0 ≤ g x) (o : X) (ho : g o = 0)
    (transfer : ∀ μ : CutMeasure X, μ.total = 1 → HasFiniteValue μ g → HasFiniteValue μ f) :
    ∃ K : C, 0 ≤ K ∧ ∀ x ∈ T, f x ≤ K * (1 + g x) := by
  rcases em (∃ K : C, 0 ≤ K ∧ ∀ x ∈ T, f x ≤ K * (1 + g x)) with ok | no
  · exact ok
  exfalso
  let b := rayBudget12.term
  let K (n : ℕ) := cutRatio (q (n : Q)) (b n) (budgetPos n)
  have K0 (n : ℕ) : 0 ≤ K n := by
    apply le_of_cut_mul_le_mul_right (budgetPos n)
    rw [zero_mul,show K n * rayBudget12.term n = q (n : Q) from cutRatio_mul_cancel _ _ _]
    apply ofBase_le_iff.mpr
    induction n with
    | zero => exact le_rfl
    | succ n ih =>
      rw [Nat.cast_succ]
      exact _root_.add_nonneg ih ConstructiveRational.zero_lt_fraction_one.le
  have bad (n : ℕ) : ∃ x ∈ T, K n * (1+g x) ≤ f x := by
    rcases em (∃ x ∈ T, K n * (1+g x) ≤ f x) with yes | no'
    · exact yes
    apply False.elim
    apply no
    refine ⟨K n,K0 n,fun x hx => ?_⟩
    rcases cut_le_total_of_em em (f x) (K n * (1+g x)) with h|h
    · exact h
    · exact (no' ⟨x,hx,h⟩).elim
  obtain ⟨S,unique,big⟩ := tests (fun n x => K n * (1+g x) ≤ f x) bad
  have pos (x : X) := onePositive.mono (le_add_of_nonneg_right (hg x))
  let w (n : ℕ) (x : X) := cutRatio (b n) (1+g x) (pos x)
  have cancel (n : ℕ) (x : X) : w n x * (1+g x) = b n := cutRatio_mul_cancel _ _ _
  have w0 (n : ℕ) (x : X) : 0 ≤ w n x := by
    apply le_of_cut_mul_le_mul_right (pos x)
    rw [zero_mul,cancel]
    exact rayBudget12.nonnegative n
  have wb (n : ℕ) (x : X) : w n x ≤ b n := by
    calc
      _ = w n x * 1 := (mul_one _).symm
      _ ≤ w n x * (1+g x) := cut_mul_le_mul_left (le_add_of_nonneg_right (hg x)) (w0 n x)
      _ = _ := cancel n x
  let atoms (n : ℕ) (x : X) : List (CutNonnegativeAtom X) :=
    [(x,⟨w n x,w0 n x⟩),(o,⟨b n-w n x,sub_nonneg.mpr (wb n x)⟩)]
  let spec (n : ℕ) (ν : CutMeasure X) := ∃ x, S n x ∧ ν = cutFiniteAtomicMeasure em (atoms n x)
  have specU (n : ℕ) : ∃! ν, spec n ν := by
    obtain ⟨x,hx,hu⟩ := unique n
    refine ⟨_,⟨x,hx,rfl⟩,?_⟩
    rintro ν ⟨y,hy,rfl⟩
    rw [hu y hy]
  let row (n : ℕ) := CutMeasure.ofUnique (spec n) (specU n)
  have eq (n : ℕ) (x : X) (hx : S n x) :
      row n = cutFiniteAtomicMeasure em (atoms n x) :=
    CutMeasure.ofUnique_eq _ _ ⟨x,hx,rfl⟩
  have total (n : ℕ) : (row n).total = rayBudget12.term n := by
    obtain ⟨x,hx,_⟩ := unique n
    rw [eq n x hx,cutFiniteAtomicMeasure_total]
    change w n x + (b n - w n x + 0) = b n
    ring
  have bd (n : ℕ) (E : Set X) (hE : MeasurableSet E) :
      (row n).value E hE ≤ rayBudget12.term n := by
    rw [← total n]
    exact CutMeasure.value_le_subset_of_em em _ hE measurableSet_univ (fun _ _ => trivial)
  let μ := CutMeasure.budgetedSum rayBudget12 row bd
  have mass : μ.total = 1 := (CutMeasure.budgetedSum_total _ _ _ total).trans rayBudget12_sum
  have finite : HasFiniteValue μ g := by
    apply hasFiniteValue_budgetedSum_of_prefix rayBudget12 row bd (B := 1)
    intro N s hs
    rw [s.integral_seriesPrefix,← rayBudget12_sum]
    refine BracketedReal.le_trans ?_ (rayBudget12.prefix_le_sum N)
    apply CutPositiveSeries.partialSum_le_of_pointwise
    intro n
    obtain ⟨x,hx,_⟩ := unique n
    rw [eq n x hx,s.integral_cutFiniteAtomicMeasure]
    apply (cutFiniteAtomicExpectation_mono (atoms n x) (fun y => (hs y).2)).trans
    change w n x * g x + ((b n - w n x) * g o + 0) ≤ b n
    rw [ho,mul_zero,_root_.add_zero,_root_.add_zero]
    exact (cut_mul_le_mul_left (le_add_of_nonneg_left onePositive.nonneg) (w0 n x)).trans_eq (cancel n x)
  obtain ⟨B,hB⟩ := transfer μ mass finite
  obtain ⟨r,hr,hBr⟩ := UniformSimpleApproximation.exists_pos_ofBase_ge B
  obtain ⟨n,hn⟩ := Archimedean.arch (r+1) (by decide : (0 : Q) < 1)
  have hrn : r+1 ≤ (n : Q) := by simpa only [nsmul_one] using hn
  obtain ⟨x,hx,_⟩ := unique n
  let s := CutSimpleFunction.relationalIndicator em ({x} : Set X) (single x) (f x)
  have sx : s.toFun x = f x := CutSimpleFunction.relationalIndicator_mem em _ _ _ rfl
  have hs : Minorant f s := by
    intro y
    rcases em (y=x) with h|h
    · subst y
      rw [sx]
      exact ⟨hf _,le_rfl⟩
    · rw [show s.toFun y = 0 from CutSimpleFunction.relationalIndicator_not_mem em _ _ _ h]
      exact ⟨le_rfl,hf _⟩
  have compare : s.integral (row n) ≤ s.integral μ := by
    have H := s.integral_seriesPrefix_le_budgetedSum rayBudget12 row bd (fun y => (hs y).1) (n+1)
    rw [s.integral_seriesPrefix,partialSum] at H
    have h0 := CutPositiveSeries.partialSum_mono_of_nonnegative
      (fun i => s.integral_nonnegative12 (row i) (fun y => (hs y).1)) (Nat.zero_le n)
    exact (le_add_of_nonneg_left h0).trans H
  have lower : q (n : Q) ≤ s.integral (row n) := by
    rw [eq n x hx,s.integral_cutFiniteAtomicMeasure]
    change _ ≤ w n x * s.toFun x + ((b n-w n x) * s.toFun o + 0)
    rw [sx,_root_.add_zero]
    calc
      _ = K n * b n := (cutRatio_mul_cancel _ _ (budgetPos n)).symm
      _ = K n * (w n x * (1+g x)) := by rw [cancel]
      _ = w n x * (K n * (1+g x)) := by ring
      _ ≤ w n x * f x := cut_mul_le_mul_left (big n x hx) (w0 n x)
      _ ≤ _ := le_add_of_nonneg_right (mul_nonneg (sub_nonneg.mpr (wb n x)) (hs o).1)
  have hnr : (n : Q) ≤ r := ofBase_le_iff.mp (lower.trans (compare.trans ((hB s hs).trans hBr)))
  exact (not_le_of_gt (lt_add_of_pos_right r ConstructiveRational.zero_lt_fraction_one)) (hrn.trans hnr)

end IntegralDomination
end PhiMeans.ChoiceFree.PHI1
