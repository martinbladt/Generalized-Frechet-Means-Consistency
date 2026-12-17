module

public import PHI1Paper.MeasureExhaustion

@[expose] public section
namespace PhiMeans.ChoiceFree
open Set BracketedReal
set_option autoImplicit false
local notation "C" => CutReal
local notation "Q" => ConstructiveRational
local notation "q" => (ofBase : Q → C)
private local instance (priority := 2000) : IsOrderedRing Q := BracketedReal.orderedRingOfStrictLinearOrder
private local instance : IsOrderedRing C := FiniteMeasurablePartition.cutOrderedRing
variable {X : Type*} [MeasurableSpace X]

/-- A least upper bound can be approached within any rational error
under explicit excluded middle. This recovers one existential index,
not a sequence of approximation indices. -/
theorem exists_sub_le_of_cutIsLUB_of_excludedMiddle
    (hEM : ∀ P : Prop, P ∨ ¬ P) {a : ℕ → C} {s : C}
    (hL : IsLUB (range a) s) {ε : Q} (hε : 0 < ε) :
    ∃ n, s - q ε ≤ a n := by
  rcases hEM (∃ n, s - q ε ≤ a n) with h | hn
  · exact h
  · have hb : s ≤ s - q ε := by
      apply hL.2
      rintro _ ⟨n, rfl⟩
      apply sub_nonpos.mp
      apply cut_le_zero_of_not_hasPositiveLowerBound
      intro hp
      exact hn ⟨n, sub_nonneg.mp hp.nonneg⟩
    have hz : q ε ≤ (0 : C) := calc
      q ε = s + (q ε - s) := by abel
      _ ≤ (s - q ε) + (q ε - s) := BracketedReal.add_le_add hb le_rfl
      _ = 0 := by abel
    exact ((not_le_of_gt hε) (ofBase_le_iff.mp hz)).elim

namespace CutMeasure

/-- An increasing measurable exhaustion of a finite measure has
arbitrarily small complement mass under explicit excluded middle. -/
theorem exists_complement_le_of_exhaustion_of_excludedMiddle (μ : CutMeasure X)
    (hEM : ∀ P : Prop, P ∨ ¬ P) (K : ℕ → Set X)
    (hK : ∀ n, MeasurableSet (K n))
    (hMono : ∀ ⦃i j : ℕ⦄, i ≤ j → K i ⊆ K j)
    (hExhaust : (⋃ n, K n) = univ) {ε : Q} (hε : 0 < ε) :
    ∃ n, μ.value (K n)ᶜ (hK n).compl ≤ q ε := by
  obtain ⟨n, hn⟩ := exists_sub_le_of_cutIsLUB_of_excludedMiddle hEM
    (μ.isLUB_value_of_exhaustion_of_excludedMiddle hEM K hK hMono hExhaust) hε
  refine ⟨n, ?_⟩
  rw [μ.value_compl_eq_sub (hK n) (fun x => hEM (x ∈ K n))]
  calc
    μ.total - μ.value (K n) (hK n) ≤ μ.total - (μ.total - q ε) :=
      sub_le_sub_left hn _
    _ = q ε := by abel

/-- The complement bound holds throughout a final segment of an
increasing measurable exhaustion. -/
theorem eventually_complement_le_of_exhaustion_of_excludedMiddle (μ : CutMeasure X)
    (hEM : ∀ P : Prop, P ∨ ¬ P) (K : ℕ → Set X)
    (hK : ∀ n, MeasurableSet (K n))
    (hMono : ∀ ⦃i j : ℕ⦄, i ≤ j → K i ⊆ K j)
    (hExhaust : (⋃ n, K n) = univ) {ε : Q} (hε : 0 < ε) :
    ∃ N, ∀ n, N ≤ n → μ.value (K n)ᶜ (hK n).compl ≤ q ε := by
  obtain ⟨N, hN⟩ := μ.exists_complement_le_of_exhaustion_of_excludedMiddle
    hEM K hK hMono hExhaust hε
  refine ⟨N, fun n hn => ?_⟩
  have hm : μ.value (K N) (hK N) ≤ μ.value (K n) (hK n) :=
    μ.value_le_of_subset (hK N) (hK n) (hMono hn)
      (fun x _ => hEM (x ∈ K N)) (fun _ hh => (hEM _).elim id (fun hn => (hh hn).elim))
  rw [μ.value_compl_eq_sub (hK N) (fun x => hEM (x ∈ K N))] at hN
  rw [μ.value_compl_eq_sub (hK n) (fun x => hEM (x ∈ K n))]
  exact (sub_le_sub_left hm _).trans hN

end CutMeasure


end PhiMeans.ChoiceFree
