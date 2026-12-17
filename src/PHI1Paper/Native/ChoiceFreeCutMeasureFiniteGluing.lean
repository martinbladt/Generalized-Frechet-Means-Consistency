module

public import PHI1Paper.Native.ChoiceFreeCutLocatedPositiveSeries
@[expose] public section

/-! # Finite measure restriction and gluing
Candidate, not kernel checked. The construction uses proposition-level
excluded middle for set identities, never a data-valued event decision.
All countable additivity inputs concern already supplied finite measures.
-/
namespace PhiMeans.ChoiceFree

open Set BracketedReal

set_option autoImplicit false

local notation "C" => CutReal
private local instance : IsOrderedRing C := FiniteMeasurablePartition.cutOrderedRing

/-- Intersection measurability with the logical premise kept explicit. -/
theorem measurableSet_inter_of_em {X : Type*} [MeasurableSpace X]
    (em : ∀ P : Prop, P ∨ ¬ P) {E F : Set X}
    (hE : MeasurableSet E) (hF : MeasurableSet F) : MeasurableSet (E ∩ F) :=
  FiniteMeasurablePartition.measurableSet_inter_of_stable hE hF
    (fun x h => (em (x ∈ E)).elim id (fun hn => (h hn).elim))
    (fun x h => (em (x ∈ F)).elim id (fun hn => (h hn).elim))

namespace CutMeasure

variable {X : Type*} [MeasurableSpace X]

/-- Event values determine the entire structure; all other fields are proofs. -/
theorem eq_of_event_values (μ ν : CutMeasure X)
    (h : ∀ E (hE : MeasurableSet E), μ.value E hE = ν.value E hE) : μ = ν := by
  cases μ with
  | mk v h0 hN hCA =>
    cases ν with
    | mk w h0' hN' hCA' =>
      have hv : v = w := funext (fun E => funext (fun hE => h E hE))
      subst w
      rfl

/-- A genuine finite restriction, on the same measurable space. -/
def restrictEvent (em : ∀ P : Prop, P ∨ ¬ P) (μ : CutMeasure X)
    (K : Set X) (hK : MeasurableSet K) : CutMeasure X where
  value E hE := μ.value (E ∩ K) (measurableSet_inter_of_em em hE hK)
  value_empty := (μ.value_congr (show (∅ : Set X) ∩ K = ∅ from
    Set.ext (fun _ => ⟨And.left,fun h => h.elim⟩)) _ _).trans μ.value_empty
  nonnegative E hE := μ.nonnegative _ _
  countablyAdditive E hD hE := by
    let F (i : ℕ) := E i ∩ K
    let hF (i : ℕ) := measurableSet_inter_of_em em (hE i) hK
    have hFD : Pairwise (fun i j => DisjointEvents (F i) (F j)) := by
      intro i j hij x hx hy
      exact hD hij x hx.1 hy.1
    have hEq : (⋃ i, F i) = (⋃ i, E i) ∩ K := by
      apply Set.ext
      intro x
      constructor
      · intro hx
        obtain ⟨i,hi⟩ := Set.mem_iUnion.mp hx
        exact ⟨Set.mem_iUnion.mpr ⟨i,hi.1⟩,hi.2⟩
      · intro hx
        obtain ⟨i,hi⟩ := Set.mem_iUnion.mp hx.1
        exact Set.mem_iUnion.mpr ⟨i,hi,hx.2⟩
    exact (μ.value_congr hEq _ _) ▸ μ.countablyAdditive F hFD hF

theorem restrictEvent_value (em : ∀ P : Prop, P ∨ ¬ P) (μ : CutMeasure X)
    {K E : Set X} (hK : MeasurableSet K) (hE : MeasurableSet E) :
    (restrictEvent em μ K hK).value E hE =
      μ.value (E ∩ K) (measurableSet_inter_of_em em hE hK) := rfl

/-- Inclusion monotonicity no longer takes any data-valued event decisions. -/
theorem value_le_subset_of_em (em : ∀ P : Prop, P ∨ ¬ P) (μ : CutMeasure X)
    {E F : Set X} (hE : MeasurableSet E) (hF : MeasurableSet F) (hSub : E ⊆ F) :
    μ.value E hE ≤ μ.value F hF :=
  μ.value_le_of_subset hE hF hSub (fun x _ => em (x ∈ E))
    (fun x h => (em (x ∈ F)).elim id (fun hn => (h hn).elim))

/-- Splitting an event by a measurable set is exact. -/
theorem value_split (em : ∀ P : Prop, P ∨ ¬ P) (μ : CutMeasure X)
    {E K : Set X} (hE : MeasurableSet E) (hK : MeasurableSet K) :
    μ.value E hE = μ.value (E ∩ K) (measurableSet_inter_of_em em hE hK) +
      μ.value (E ∩ Kᶜ) (measurableSet_inter_of_em em hE hK.compl) := by
  have hEq : (E ∩ K) ∪ (E ∩ Kᶜ) = E := by
    apply Set.ext
    intro x
    exact ⟨fun h => h.elim And.left And.left,
      fun hx => (em (x ∈ K)).elim (fun hk => Or.inl ⟨hx,hk⟩) (fun hk => Or.inr ⟨hx,hk⟩)⟩
  exact (μ.value_congr hEq _ hE).symm.trans
    (μ.value_union_of_disjoint (measurableSet_inter_of_em em hE hK)
      (measurableSet_inter_of_em em hE hK.compl) (fun _ hx hy => hy.2 hx.2))

/-- Finite subadditivity on two arbitrary measurable events. -/
theorem value_union_le_of_em (em : ∀ P : Prop, P ∨ ¬ P) (μ : CutMeasure X)
    {E F : Set X} (hE : MeasurableSet E) (hF : MeasurableSet F) :
    μ.value (E ∪ F) (measurableSet_union hE hF) ≤ μ.value E hE + μ.value F hF := by
  let D := F ∩ Eᶜ
  let hD := measurableSet_inter_of_em em hF hE.compl
  have hEq : E ∪ D = E ∪ F := by
    apply Set.ext
    intro x
    constructor
    · exact fun h => h.elim Or.inl (fun hd => Or.inr hd.1)
    · rintro (hx | hx)
      · exact Or.inl hx
      · exact (em (x ∈ E)).elim Or.inl (fun hn => Or.inr ⟨hx,hn⟩)
  calc
    _ = μ.value (E ∪ D) (measurableSet_union hE hD) := μ.value_congr hEq.symm _ _
    _ = μ.value E hE + μ.value D hD := μ.value_union_of_disjoint hE hD (fun _ hx hy => hy.2 hx)
    _ ≤ _ := BracketedReal.add_le_add le_rfl (value_le_subset_of_em em μ hD hF (fun _ hx => hx.1))

/-- Two increasing sequences with located suprema have the expected
supremum for their synchronized sums. Only a finite maximum of indices is used. -/
theorem isLUB_add_increasing (a b : ℕ → C) {A B : C}
    (ha : Monotone a) (hb : Monotone b)
    (hA : IsLUB (range a) A) (hB : IsLUB (range b) B) :
    IsLUB (range (fun n => a n+b n)) (A+B) := by
  constructor
  · rintro _ ⟨n,rfl⟩
    exact BracketedReal.add_le_add (hA.1 ⟨n,rfl⟩) (hB.1 ⟨n,rfl⟩)
  · intro c hc
    apply le_sub_iff_add_le.mp
    apply hA.2
    rintro _ ⟨n,rfl⟩
    apply le_sub_iff_add_le.mpr
    rw [_root_.add_comm]
    apply le_sub_iff_add_le.mp
    apply hB.2
    rintro _ ⟨m,rfl⟩
    apply le_sub_iff_add_le.mpr
    rw [_root_.add_comm]
    exact (BracketedReal.add_le_add (ha (le_max_left n m)) (hb (le_max_right n m))).trans
      (hc ⟨max n m,rfl⟩)

/-- Addition of two finite countably additive measures. -/
def addFinite (μ ν : CutMeasure X) : CutMeasure X where
  value E hE := μ.value E hE + ν.value E hE
  value_empty := by rw [μ.value_empty,ν.value_empty,_root_.add_zero]
  nonnegative E hE := BracketedReal.add_nonneg (μ.nonnegative E hE) (ν.nonnegative E hE)
  countablyAdditive E hD hE := by
    let a (n : ℕ) := μ.value (E n) (hE n)
    let b (n : ℕ) := ν.value (E n) (hE n)
    have h := isLUB_add_increasing (partialSum a) (partialSum b)
      (CutPositiveSeries.partialSum_mono_of_nonnegative (fun n => μ.nonnegative (E n) (hE n)))
      (CutPositiveSeries.partialSum_mono_of_nonnegative (fun n => ν.nonnegative (E n) (hE n)))
      (μ.countablyAdditive E hD hE) (ν.countablyAdditive E hD hE)
    have he : partialSum (fun n => a n+b n) = fun n => partialSum a n+partialSum b n :=
      funext (partialSum_add_pointwise a b)
    change IsLUB (range (partialSum (fun n => a n+b n))) _
    rw [he]
    exact h

end CutMeasure
end PhiMeans.ChoiceFree
