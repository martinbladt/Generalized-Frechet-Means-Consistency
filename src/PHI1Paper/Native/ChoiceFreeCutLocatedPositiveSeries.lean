module

public import PHI1ACFree.Native.ChoiceFreeUniformIntegral
public import PHI1ACFree.Native.ChoiceFreeSummableBounds
@[expose] public section

/-! # Located sums of nonnegative cut-valued series -/

namespace PhiMeans.ChoiceFree

open BracketedReal Set

local notation "C" => CutReal
local notation "Q" => ConstructiveRational

private local instance (priority := 2000) : IsOrderedRing Q :=
  BracketedReal.orderedRingOfStrictLinearOrder
private local instance : IsOrderedRing C := FiniteMeasurablePartition.cutOrderedRing
private local instance (priority := 2000) : AddRightReflectLE C where
  le_of_add_le_add_right {a x y} h := calc
    x = (x+a)+(-a) := by abel
    _ ≤ (y+a)+(-a) := BracketedReal.add_le_add h (BracketedReal.le_refl _)
    _ = y := by abel

/-- The recursive finite sum equals the sum over the corresponding list. -/
theorem partialSum_eq_list_sum {A : Type*} [AddMonoid A] (f : ℕ → A) (n : ℕ) :
    partialSum f n = ((List.range n).map f).sum := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [partialSum,List.range_succ,List.map_append,List.sum_append,← ih]
    simp only [List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,_root_.add_zero]

theorem partialSum_add_pointwise (f g : ℕ → C) (n : ℕ) :
    partialSum (fun i => f i+g i) n = partialSum f n+partialSum g n := by
  induction n with
  | zero => exact (_root_.add_zero (0 : C)).symm
  | succ n ih =>
    change partialSum (fun i => f i+g i) n+(f n+g n) =
      (partialSum f n+f n)+(partialSum g n+g n)
    rw [ih]
    abel

theorem cut_list_sum_map_le {A : Type*} (L : List A) {f g : A → C}
    (h : ∀ x ∈ L, f x ≤ g x) : (L.map f).sum ≤ (L.map g).sum := by
  induction L with
  | nil => exact le_rfl
  | cons a L ih =>
    exact BracketedReal.add_le_add (h a List.mem_cons_self)
      (ih (fun x hx => h x (List.mem_cons_of_mem _ hx)))

/-- A series of nonnegative cuts with a witnessed Cauchy tail modulus. -/
structure CutPositiveSeries where
  term : ℕ → C
  nonnegative : ∀ j, 0 ≤ term j
  cutoff : ℕ → ℕ
  tail : ∀ k n, cutoff k ≤ n →
    partialSum term n-partialSum term (cutoff k) ≤ ofBase (natReciprocal k)

namespace CutPositiveSeries

theorem partialSum_gap_le_of_pointwise {f g : ℕ → C} (h : ∀ j, f j ≤ g j) {N n : ℕ} (hN : N ≤ n) :
    partialSum f n-partialSum f N ≤ partialSum g n-partialSum g N := by
  induction hN with
  | refl => rw [sub_self,sub_self]
  | @step n _ ih =>
    change (partialSum f n+f n)-partialSum f N ≤ (partialSum g n+g n)-partialSum g N
    calc
      _ = (partialSum f n-partialSum f N)+f n := by abel
      _ ≤ (partialSum g n-partialSum g N)+g n := BracketedReal.add_le_add ih (h n)
      _ = _ := by abel

theorem partialSum_le_of_pointwise {f g : ℕ → C} (h : ∀ j, f j ≤ g j) (n : ℕ) :
    partialSum f n ≤ partialSum g n := by
  simpa only [partialSum,sub_zero] using partialSum_gap_le_of_pointwise h (Nat.zero_le n)

/-- A termwise dominated nonnegative series inherits the same tail
modulus. -/
def dominated (S : CutPositiveSeries) (f : ℕ → C) (h₀ : ∀ j, 0 ≤ f j) (h : ∀ j, f j ≤ S.term j) :
    CutPositiveSeries where
  term := f
  nonnegative := h₀
  cutoff := S.cutoff
  tail k n hn := (partialSum_gap_le_of_pointwise h hn).trans (S.tail k n hn)

theorem partialSum_mono_of_nonnegative {f : ℕ → C} (h : ∀ j, 0 ≤ f j) :
    Monotone (partialSum f) := by
  intro m n hmn
  induction hmn with
  | refl => exact le_rfl
  | @step n _ ih =>
    exact ih.trans (le_add_of_nonneg_right (h n))

theorem prefix_mono (S : CutPositiveSeries) : Monotone (partialSum S.term) :=
  partialSum_mono_of_nonnegative S.nonnegative

theorem prefix_cauchy (S : CutPositiveSeries) : IsCutCauchy (partialSum S.term) := by
  intro ε hε
  obtain ⟨k,hk⟩ := exists_mul_natReciprocal_lt 1 hε
  have hSmall : natReciprocal k ≤ ε := by simpa only [one_mul] using (hk k le_rfl).le
  refine ⟨S.cutoff k,fun m hm n hn => ?_⟩
  have H := (sub_le_sub_left (S.prefix_mono hn) (partialSum S.term m)).trans
    ((S.tail k m hm).trans (ofBase_le_iff.mpr hSmall))
  exact (sub_le_iff_le_add.mp H).trans_eq (_root_.add_comm _ _)

/-- The cut-valued sum of the series. -/
def sum (S : CutPositiveSeries) : C := limitOfCutCauchy _ S.prefix_cauchy

theorem prefix_converges (S : CutPositiveSeries) : CutConvergesTo (partialSum S.term) S.sum :=
  limitOfCutCauchy_converges S.prefix_cauchy

theorem prefix_le_sum (S : CutPositiveSeries) (n : ℕ) : partialSum S.term n ≤ S.sum := by
  apply le_of_forall_le_add_ofBase
  intro ε hε
  obtain ⟨N,hN⟩ := S.prefix_converges ε hε
  exact (S.prefix_mono (le_max_left n N)).trans (hN (max n N) (le_max_right n N)).1

theorem sum_le_of_prefix_bound (S : CutPositiveSeries) {B : C} (hB : ∀ n, partialSum S.term n ≤ B) :
    S.sum ≤ B := by
  apply le_of_forall_le_add_ofBase
  intro ε hε
  obtain ⟨N,hN⟩ := S.prefix_converges ε hε
  exact (hN N le_rfl).2.trans (BracketedReal.add_le_add (hB N) le_rfl)

/-- The same modulus bounds the gap from a late prefix to the sum. -/
theorem sum_sub_prefix_le (S : CutPositiveSeries) {k n : ℕ} (hn : S.cutoff k ≤ n) :
    S.sum-partialSum S.term n ≤ ofBase (natReciprocal k) := by
  apply sub_le_iff_le_add.mpr
  apply S.sum_le_of_prefix_bound
  intro m
  rcases Nat.le_total (S.cutoff k) m with hm | hm
  · have H := (sub_le_sub_left (S.prefix_mono hn) (partialSum S.term m)).trans (S.tail k m hm)
    exact sub_le_iff_le_add.mp H
  · have H := S.prefix_mono (hm.trans hn)
    exact H.trans (le_add_of_nonneg_left (ofBase_le_iff.mpr (natReciprocal_pos k).le))

theorem isLUB_prefix (S : CutPositiveSeries) : IsLUB (range (partialSum S.term)) S.sum := by
  constructor
  · rintro _ ⟨n,rfl⟩
    exact S.prefix_le_sum n
  · intro _ h
    exact S.sum_le_of_prefix_bound (fun n => h (Set.mem_range_self n))

theorem sum_congr_terms {S T : CutPositiveSeries} (h : S.term = T.term) : S.sum = T.sum := by
  apply BracketedReal.le_antisymm
  · exact S.sum_le_of_prefix_bound (fun n => h.symm ▸ T.prefix_le_sum n)
  · exact T.sum_le_of_prefix_bound (fun n => h ▸ S.prefix_le_sum n)

theorem add_sums_eq_of_terms {S T V : CutPositiveSeries} (h : ∀ i, S.term i+T.term i = V.term i) :
    S.sum+T.sum = V.sum := by
  have hPrefix : (fun n => partialSum S.term n+partialSum T.term n) = partialSum V.term :=
    funext fun n => (partialSum_add_pointwise S.term T.term n).symm.trans
      (congrArg (fun f => partialSum f n) (funext h))
  have hConv := UniformSimpleApproximation.cutConvergesTo_add S.prefix_converges T.prefix_converges
  rw [hPrefix] at hConv
  exact hConv.unique V.prefix_converges

theorem sum_nonnegative (S : CutPositiveSeries) : 0 ≤ S.sum := S.prefix_le_sum 0

private theorem partialSum_listGetD (L : List C) (n : ℕ) :
    partialSum (fun i => L.getD i 0) n = (L.take n).sum := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [partialSum, ih]
    by_cases hn : n < L.length
    · rw [List.take_succ_eq_append_getElem hn, List.sum_append, ← List.getElem_eq_getD 0 (h := hn)]
      simp only [List.sum_cons,List.sum_nil,_root_.add_zero]
    · have hL : L.length ≤ n := Nat.le_of_not_gt hn
      rw [List.take_of_length_le hL, List.take_of_length_le (hL.trans (Nat.le_succ n)),
        List.getD_eq_getElem?_getD, List.getElem?_eq_none_iff.mpr hL]
      exact _root_.add_zero _

/-- A finite list of nonnegative terms, padded by zeros. -/
def ofList (L : List C) (hL : ∀ x ∈ L, 0 ≤ x) : CutPositiveSeries where
  term i := L.getD i 0
  nonnegative i := by
    by_cases hi : i < L.length
    · rw [← List.getElem_eq_getD 0 (h := hi)]
      exact hL _ (List.getElem_mem hi)
    · rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none_iff.mpr (Nat.le_of_not_gt hi)]
      exact le_rfl
  cutoff _ := L.length
  tail k n hn := by
    rw [partialSum_listGetD,partialSum_listGetD,List.take_of_length_le hn,List.take_length,sub_self]
    exact ofBase_le_iff.mpr (natReciprocal_pos k).le

@[simp] theorem ofList_term (L : List C) (hL : ∀ x ∈ L, 0 ≤ x) (i : ℕ) :
    (ofList L hL).term i = L.getD i 0 := rfl

theorem ofList_sum (L : List C) (hL : ∀ x ∈ L, 0 ≤ x) : (ofList L hL).sum = L.sum := by
  let S := ofList L hL
  have hExact : partialSum S.term L.length = L.sum := (partialSum_listGetD L _).trans
    (congrArg List.sum (List.take_of_length_le le_rfl))
  apply BracketedReal.le_antisymm
  · apply S.sum_le_of_prefix_bound
    intro n
    exact (S.prefix_mono (le_max_left n L.length)).trans_eq
      ((partialSum_listGetD L _).trans (congrArg List.sum (List.take_of_length_le (le_max_right n L.length))))
  · exact hExact.symm.trans_le (S.prefix_le_sum L.length)

end CutPositiveSeries

end PhiMeans.ChoiceFree
