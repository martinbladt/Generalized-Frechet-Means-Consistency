module

public import PHI1Paper.LossElementary
public import PHI1Paper.Native.ChoiceFreeCutMeasureLimitsOfEM

@[expose] public section

namespace PhiMeans.ChoiceFree

open Set BracketedReal

set_option autoImplicit false

local notation "C" => CutReal
local notation "Q" => ConstructiveRational
local notation "q" => (ofBase : Q → C)

private local instance (priority := 2000) : IsOrderedRing Q :=
  BracketedReal.orderedRingOfStrictLinearOrder

private local instance : IsOrderedRing C := FiniteMeasurablePartition.cutOrderedRing

universe u w

variable {X : Type u}

private theorem stable_of_excludedMiddle (hEM : ∀ P : Prop, P ∨ ¬ P)
    {P : Prop} (h : ¬¬ P) : P :=
  (hEM P).elim (fun hp => hp) (fun hn => (h hn).elim)

private def exhaustionShell (K : ℕ → Set X) : ℕ → Set X
  | 0 => K 0
  | n + 1 => K (n + 1) \ K n

private theorem exhaustionShell_subset (K : ℕ → Set X) (n : ℕ) :
    exhaustionShell K n ⊆ K n := by
  cases n with
  | zero => exact fun _ hx => hx
  | succ n => exact fun _ hx => hx.1

private theorem exhaustionShell_disjoint (K : ℕ → Set X)
    (hMono : ∀ ⦃i j : ℕ⦄, i ≤ j → K i ⊆ K j) :
    Pairwise (fun i j => DisjointEvents (exhaustionShell K i) (exhaustionShell K j)) := by
  have hlt : ∀ i j, i < j →
      DisjointEvents (exhaustionShell K i) (exhaustionShell K j) := by
    intro i j hij x hxi hxj
    cases j with
    | zero => exact (Nat.not_lt_zero i hij).elim
    | succ j =>
      exact hxj.2 (hMono (Nat.le_of_lt_succ hij) (exhaustionShell_subset K i hxi))
  intro i j hij
  rcases Nat.lt_or_gt_of_ne hij with h | h
  · exact hlt i j h
  · exact fun x hxi hxj => hlt j i h x hxj hxi

private theorem exhaustionShell_partition (hEM : ∀ P : Prop, P ∨ ¬ P)
    (K : ℕ → Set X) (hMono : ∀ ⦃i j : ℕ⦄, i ≤ j → K i ⊆ K j) (n : ℕ) :
    K n ∪ exhaustionShell K (n + 1) = K (n + 1) := by
  apply Set.ext
  intro x
  constructor
  · intro hx
    exact hx.elim (fun h => hMono (Nat.le_succ n) h) (fun h => h.1)
  · intro hx
    rcases hEM (x ∈ K n) with h | h
    · exact Or.inl h
    · exact Or.inr ⟨hx, h⟩

private theorem mem_exhaustionShell (hEM : ∀ P : Prop, P ∨ ¬ P)
    (K : ℕ → Set X) : ∀ n x, x ∈ K n → ∃ i, x ∈ exhaustionShell K i := by
  intro n
  induction n with
  | zero => exact fun x hx => ⟨0, hx⟩
  | succ n ih =>
    intro x hx
    rcases hEM (x ∈ K n) with h | h
    · exact ih x h
    · exact ⟨n + 1, hx, h⟩

private theorem iUnion_exhaustionShell (hEM : ∀ P : Prop, P ∨ ¬ P)
    (K : ℕ → Set X) : (⋃ n, exhaustionShell K n) = ⋃ n, K n := by
  apply Set.ext
  intro x
  constructor
  · intro hx
    obtain ⟨n, hn⟩ := Set.mem_iUnion.mp hx
    exact Set.mem_iUnion.mpr ⟨n, exhaustionShell_subset K n hn⟩
  · intro hx
    obtain ⟨n, hn⟩ := Set.mem_iUnion.mp hx
    exact Set.mem_iUnion.mpr (mem_exhaustionShell hEM K n x hn)

variable [MeasurableSpace X]

private theorem measurable_exhaustionShell (hEM : ∀ P : Prop, P ∨ ¬ P)
    (K : ℕ → Set X) (hK : ∀ n, MeasurableSet (K n)) :
    ∀ n, MeasurableSet (exhaustionShell K n)
  | 0 => hK 0
  | n + 1 => measurableSet_diff_of_stable (hK n) (hK (n + 1))
      (fun _ => stable_of_excludedMiddle hEM)

private theorem partialSum_exhaustionShell (μ : CutMeasure X)
    (hEM : ∀ P : Prop, P ∨ ¬ P) (K : ℕ → Set X)
    (hK : ∀ n, MeasurableSet (K n))
    (hMono : ∀ ⦃i j : ℕ⦄, i ≤ j → K i ⊆ K j) (n : ℕ) :
    partialSum (fun i => μ.value (exhaustionShell K i)
      (measurable_exhaustionShell hEM K hK i)) (n + 1) = μ.value (K n) (hK n) := by
  induction n with
  | zero =>
    change 0 + μ.value (K 0) (hK 0) = μ.value (K 0) (hK 0)
    exact _root_.zero_add _
  | succ n ih =>
    change partialSum (fun i => μ.value (exhaustionShell K i)
      (measurable_exhaustionShell hEM K hK i)) (n + 1) +
        μ.value (exhaustionShell K (n + 1))
          (measurable_exhaustionShell hEM K hK (n + 1)) = _
    rw [ih]
    have hd : DisjointEvents (K n) (exhaustionShell K (n + 1)) :=
      fun _ hx hy => hy.2 hx
    exact (μ.value_union_of_disjoint (hK n)
      (measurable_exhaustionShell hEM K hK (n + 1)) hd).symm.trans
        (μ.value_congr (exhaustionShell_partition hEM K hMono n) _ _)

namespace CutMeasure

/-- Countable additivity on the fixed successive shells implies
continuity from below under explicit propositional excluded middle. -/
theorem isLUB_value_iUnion_of_monotone_of_excludedMiddle (μ : CutMeasure X)
    (hEM : ∀ P : Prop, P ∨ ¬ P) (K : ℕ → Set X)
    (hK : ∀ n, MeasurableSet (K n))
    (hMono : ∀ ⦃i j : ℕ⦄, i ≤ j → K i ⊆ K j) :
    IsLUB (range (fun n => μ.value (K n) (hK n)))
      (μ.value (⋃ n, K n) (MeasurableSpace.measurableSet_iUnion _ K hK)) := by
  have hL : IsLUB (range (partialSum (fun i => μ.value (exhaustionShell K i)
      (measurable_exhaustionShell hEM K hK i))))
      (μ.value (⋃ n, K n) (MeasurableSpace.measurableSet_iUnion _ K hK)) :=
    (μ.value_congr (iUnion_exhaustionShell hEM K) _ _) ▸
      μ.countablyAdditive (exhaustionShell K) (exhaustionShell_disjoint K hMono)
        (measurable_exhaustionShell hEM K hK)
  constructor
  · rintro _ ⟨n, rfl⟩
    exact hL.1 ⟨n + 1, partialSum_exhaustionShell μ hEM K hK hMono n⟩
  · intro t ht
    apply hL.2
    rintro _ ⟨n, rfl⟩
    cases n with
    | zero => exact (μ.nonnegative (K 0) (hK 0)).trans (ht ⟨0, rfl⟩)
    | succ n =>
      rw [partialSum_exhaustionShell μ hEM K hK hMono n]
      exact ht ⟨n, rfl⟩

/-- The masses of an increasing measurable exhaustion have total mass
as their least upper bound. -/
theorem isLUB_value_of_exhaustion_of_excludedMiddle (μ : CutMeasure X)
    (hEM : ∀ P : Prop, P ∨ ¬ P) (K : ℕ → Set X)
    (hK : ∀ n, MeasurableSet (K n))
    (hMono : ∀ ⦃i j : ℕ⦄, i ≤ j → K i ⊆ K j)
    (hExhaust : (⋃ n, K n) = univ) :
    IsLUB (range (fun n => μ.value (K n) (hK n))) μ.total := by
  have hv : μ.value (⋃ n, K n) (MeasurableSpace.measurableSet_iUnion _ K hK) =
      μ.total := μ.value_congr hExhaust _ measurableSet_univ
  rw [← hv]
  exact isLUB_value_iUnion_of_monotone_of_excludedMiddle μ hEM K hK hMono

end CutMeasure

end PhiMeans.ChoiceFree
