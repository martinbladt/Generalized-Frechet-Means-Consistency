module

public import Mathlib.MeasureTheory.MeasurableSpace.Defs
public import Mathlib.Order.Bounds.Defs
public import PHI1ACFree.Native.ChoiceFreeRational
@[expose] public section

/-! # Finite measures with ordered additive values

The primitive measurable-space interface uses countable unions indexed by the natural numbers.
An ordered finite measure assigns values only to measurable events and expresses countable
additivity through the least upper bound of the partial sums. This does not require
an ambient supremum operation on all sets of values.
-/

open Set

namespace PhiMeans.ChoiceFree

variable {X R : Type*}

private def binaryEvents (s t : Set X) : ℕ → Set X
  | 0 => s
  | 1 => t
  | _ + 2 => ∅

private theorem iUnion_binaryEvents (s t : Set X) : (⋃ n, binaryEvents s t n) = s ∪ t := by
  apply Set.ext
  intro x
  constructor
  · intro hx
    obtain ⟨n, hn⟩ := Set.mem_iUnion.mp hx
    match n with
    | 0 => exact Or.inl hn
    | 1 => exact Or.inr hn
    | _ + 2 => exact False.elim hn
  · rintro (hs | ht)
    · exact Set.mem_iUnion.mpr ⟨0, hs⟩
    · exact Set.mem_iUnion.mpr ⟨1, ht⟩

private theorem measurableSet_binaryEvents [MeasurableSpace X] {s t : Set X}
    (hs : MeasurableSet s) (ht : MeasurableSet t) : ∀ n : ℕ, MeasurableSet (binaryEvents s t n)
  | 0 => hs
  | 1 => ht
  | _ + 2 => MeasurableSet.empty

/-- Binary union in a measurable space, using the primitive natural-number union field. -/
theorem measurableSet_union [MeasurableSpace X] {s t : Set X}
    (hs : MeasurableSet s) (ht : MeasurableSet t) : MeasurableSet (s ∪ t) := by
  rw [← iUnion_binaryEvents]
  exact MeasurableSpace.measurableSet_iUnion _ _ (measurableSet_binaryEvents hs ht)

/-- Measurability of the whole space follows by complementing the empty event. -/
theorem measurableSet_univ [MeasurableSpace X] : MeasurableSet (univ : Set X) := by
  have he : (∅ : Set X)ᶜ = univ :=
    Set.ext (fun _ => ⟨fun _ => trivial, fun _ h => h⟩)
  rw [← he]
  exact MeasurableSet.empty.compl

/-- A difference is measurable when membership in the larger event is stable under double
negation. -/
theorem measurableSet_diff_of_stable [MeasurableSpace X] {s t : Set X}
    (hs : MeasurableSet s) (ht : MeasurableSet t) (hstable : ∀ x : X, ¬¬ (x ∈ t) → x ∈ t) :
    MeasurableSet (t \ s) := by
  have he : t \ s = (tᶜ ∪ s)ᶜ := by
    apply Set.ext
    intro x
    exact ⟨fun ⟨htx, hsx⟩ h => h.elim (fun hnt => hnt htx) hsx,
      fun h => ⟨hstable x (fun hnt => h (Or.inl hnt)), fun hsx => h (Or.inr hsx)⟩⟩
  rw [he]
  exact (measurableSet_union ht.compl hs).compl

/-- Disjoint events have no point in common. -/
def DisjointEvents (s t : Set X) : Prop := ∀ x : X, x ∈ s → x ∈ t → False

private theorem binaryEvents_disjoint {s t : Set X} (hst : DisjointEvents s t) :
    Pairwise (fun i j => DisjointEvents (binaryEvents s t i) (binaryEvents s t j)) := by
  intro i j hij
  match i, j with
  | 0, 0 => exact (hij rfl).elim
  | 1, 1 => exact (hij rfl).elim
  | 0, 1 => exact hst
  | 1, 0 => exact fun x ht hs => hst x hs ht
  | 0, _ + 2 => exact fun _ _ h => h
  | 1, _ + 2 => exact fun _ _ h => h
  | _ + 2, _ => exact fun _ h _ => h

/-- The sum of the first n terms of a sequence, computed by recursion. -/
def partialSum [Zero R] [Add R] (f : ℕ → R) : ℕ → R
  | 0 => 0
  | n + 1 => partialSum f n + f n

/-- A measure taking finite values in an ordered additive monoid. The range of the partial sums
has the value of the union as its least upper bound for every disjoint measurable sequence. -/
structure FiniteOrderedMeasure (X R : Type*) [MeasurableSpace X] [AddCommMonoid R] [PartialOrder R] where
  value : (s : Set X) → MeasurableSet s → R
  value_empty : value ∅ MeasurableSet.empty = 0
  nonnegative : ∀ s (hs : MeasurableSet s), 0 ≤ value s hs
  countablyAdditive : ∀ (f : ℕ → Set X), Pairwise (fun i j => DisjointEvents (f i) (f j)) →
    ∀ hf : (∀ n, MeasurableSet (f n)),
      IsLUB (range (partialSum fun n => value (f n) (hf n)))
        (value (⋃ n, f n) (MeasurableSpace.measurableSet_iUnion _ f hf))

/-- The same measure interface with values in the constructive real cuts. -/
abbrev CutMeasure (X : Type*) [MeasurableSpace X] := FiniteOrderedMeasure X CutReal

namespace FiniteOrderedMeasure

variable [MeasurableSpace X] [AddCommMonoid R] [PartialOrder R]

/-- The finite total mass, in the same scalar type as the event values. -/
def total (μ : FiniteOrderedMeasure X R) : R := μ.value univ measurableSet_univ

theorem value_congr (μ : FiniteOrderedMeasure X R) {s t : Set X} (h : s = t)
    (hs : MeasurableSet s) (ht : MeasurableSet t) : μ.value s hs = μ.value t ht := by
  subst t
  rfl

/-- The zero measure on any measurable space. -/
def zero : FiniteOrderedMeasure X R where
  value _ _ := 0
  value_empty := rfl
  nonnegative _ _ := le_rfl
  countablyAdditive _ _ _ := by
    have hz (n : ℕ) : partialSum (fun _ => (0 : R)) n = 0 := by
      induction n with
      | zero => rfl
      | succ n ih => rw [partialSum, ih, add_zero]
    constructor
    · rintro _ ⟨n, rfl⟩
      exact (hz n).le
    · intro r hr
      exact hr ⟨0, rfl⟩

/-- Pushforward gives the preimage event's mass to each measurable event in the target. -/
def map {Y : Type*} [MeasurableSpace Y] (μ : FiniteOrderedMeasure X R) (f : X → Y)
    (hf : Measurable f) : FiniteOrderedMeasure Y R where
  value s hs := μ.value (f ⁻¹' s) (hf hs)
  value_empty := μ.value_empty
  nonnegative s hs := μ.nonnegative _ (hf hs)
  countablyAdditive g hg hd := by
    let events (n : ℕ) := f ⁻¹' g n
    have hm (n : ℕ) : MeasurableSet (events n) := hf (hd n)
    have hdisjoint : Pairwise (fun i j => DisjointEvents (events i) (events j)) := by
      intro i j hij
      exact fun x hx hy => hg hij (f x) hx hy
    have hu : (⋃ n, events n) = f ⁻¹' (⋃ n, g n) := by
      apply Set.ext
      intro x
      constructor
      · intro hx
        obtain ⟨n, hn⟩ := Set.mem_iUnion.mp hx
        exact Set.mem_iUnion.mpr ⟨n, hn⟩
      · intro hx
        have hx' : f x ∈ ⋃ n, g n := hx
        obtain ⟨n, hn⟩ := Set.mem_iUnion.mp hx'
        exact Set.mem_iUnion.mpr ⟨n, hn⟩
    exact (μ.value_congr hu _ _) ▸ μ.countablyAdditive events hdisjoint hm

/-- Pushforward preserves the total mass. -/
theorem total_map {Y : Type*} [MeasurableSpace Y] (μ : FiniteOrderedMeasure X R) (f : X → Y)
    (hf : Measurable f) : (μ.map f hf).total = μ.total := rfl

variable [IsOrderedAddMonoid R]

private theorem left_le_union_sum (μ : FiniteOrderedMeasure X R) {s t : Set X}
    (hs : MeasurableSet s) (ht : MeasurableSet t) :
    μ.value s hs ≤ μ.value s hs + μ.value t ht := by
  simpa only [add_zero] using
    IsOrderedAddMonoid.add_le_add_right _ _ (μ.nonnegative t ht) (μ.value s hs)

/-- Countable additivity implies finite additivity by extending a disjoint pair by empty events. -/
theorem value_union_of_disjoint (μ : FiniteOrderedMeasure X R) {s t : Set X}
    (hs : MeasurableSet s) (ht : MeasurableSet t) (hst : DisjointEvents s t) :
    μ.value (s ∪ t) (measurableSet_union hs ht) = μ.value s hs + μ.value t ht := by
  let f := binaryEvents s t
  let hf := measurableSet_binaryEvents hs ht
  let a (n : ℕ) := μ.value (f n) (hf n)
  have ha (n : ℕ) : partialSum a (n + 2) = μ.value s hs + μ.value t ht := by
    induction n with
    | zero =>
      change 0 + μ.value s hs + μ.value t ht = _
      rw [zero_add]
    | succ n ih =>
      change partialSum a (n + 2) + μ.value ∅ MeasurableSet.empty = _
      rw [ih, μ.value_empty, add_zero]
  have hL : IsLUB (range (partialSum a)) (μ.value (s ∪ t) (measurableSet_union hs ht)) :=
    (μ.value_congr (iUnion_binaryEvents s t) _ _) ▸
      μ.countablyAdditive f (binaryEvents_disjoint hst) hf
  apply le_antisymm
  · apply hL.2
    rintro _ ⟨n, rfl⟩
    match n with
    | 0 => exact (μ.nonnegative s hs).trans (μ.left_le_union_sum hs ht)
    | 1 =>
      change 0 + μ.value s hs ≤ _
      rw [zero_add]
      exact μ.left_le_union_sum hs ht
    | k + 2 => exact (ha k).le
  · exact hL.1 ⟨2, ha 0⟩

/-- A measurable disjoint partition gives both its value and monotonicity on its first part. -/
theorem value_le_of_disjoint_partition (μ : FiniteOrderedMeasure X R) {s t u : Set X}
    (hs : MeasurableSet s) (ht : MeasurableSet t) (hu : MeasurableSet u)
    (hsu : DisjointEvents s u) (hp : s ∪ u = t) : μ.value s hs ≤ μ.value t ht :=
  calc
    _ ≤ μ.value s hs + μ.value u hu := μ.left_le_union_sum hs hu
    _ = μ.value (s ∪ u) (measurableSet_union hs hu) := (μ.value_union_of_disjoint hs hu hsu).symm
    _ = _ := μ.value_congr hp _ _

/-- Inclusion is monotone when the smaller event has an explicit membership dichotomy inside
the larger event and the larger event has stable membership. -/
theorem value_le_of_subset (μ : FiniteOrderedMeasure X R) {s t : Set X}
    (hs : MeasurableSet s) (ht : MeasurableSet t) (hsub : s ⊆ t)
    (hsplit : ∀ x ∈ t, x ∈ s ∨ x ∉ s) (hstable : ∀ x : X, ¬¬ (x ∈ t) → x ∈ t) :
    μ.value s hs ≤ μ.value t ht := by
  refine μ.value_le_of_disjoint_partition hs ht (measurableSet_diff_of_stable hs ht hstable) ?_ ?_
  · exact fun _ hx hy => hy.2 hx
  · apply Set.ext
    intro x
    exact ⟨fun hx => hx.elim (fun h => hsub h) (fun h => h.1),
      fun hx => (hsplit x hx).elim Or.inl (fun h => Or.inr ⟨hx, h⟩)⟩

/-- The mass of a decidable event and of its complement sum to total mass. -/
theorem value_add_compl (μ : FiniteOrderedMeasure X R) {s : Set X} (hs : MeasurableSet s)
    (hm : ∀ x : X, x ∈ s ∨ x ∉ s) : μ.value s hs + μ.value sᶜ hs.compl = μ.total := by
  have hd : DisjointEvents s sᶜ := fun _ hx hnx => hnx hx
  have hpart : s ∪ sᶜ = univ := Set.ext (fun x => ⟨fun _ => trivial, fun _ => hm x⟩)
  exact (μ.value_union_of_disjoint hs hs.compl hd).symm.trans (μ.value_congr hpart _ _)

/-- The mass of a decidable event cannot exceed the total mass. -/
theorem value_le_total (μ : FiniteOrderedMeasure X R) {s : Set X} (hs : MeasurableSet s)
    (hm : ∀ x : X, x ∈ s ∨ x ∉ s) : μ.value s hs ≤ μ.total :=
  (μ.left_le_union_sum hs hs.compl).trans_eq (μ.value_add_compl hs hm)

end FiniteOrderedMeasure

namespace FiniteOrderedMeasure

variable [MeasurableSpace X] [AddCommGroup R] [PartialOrder R] [IsOrderedAddMonoid R]

/-- The probability-style complement identity in an ordered additive group. -/
theorem value_compl_eq_sub (μ : FiniteOrderedMeasure X R) {s : Set X} (hs : MeasurableSet s)
    (hm : ∀ x : X, x ∈ s ∨ x ∉ s) : μ.value sᶜ hs.compl = μ.total - μ.value s hs := by
  rw [← μ.value_add_compl hs hm, add_sub_cancel_left]

end FiniteOrderedMeasure

/-- A finite cut-valued measure with total mass one. -/
abbrev CutProbability (X : Type*) [MeasurableSpace X] :=
  { μ : CutMeasure X // μ.total = BracketedReal.ofBase (1 : ConstructiveRational) }

namespace CutProbability

variable [MeasurableSpace X]

/-- A measurable image of a probability is still a probability. -/
def map {Y : Type*} [MeasurableSpace Y] (μ : CutProbability X) (f : X → Y) (hf : Measurable f) :
    CutProbability Y :=
  ⟨μ.1.map f hf, (μ.1.total_map f hf).trans μ.2⟩

/-- A decidable event's complement has probability one minus the event probability. -/
theorem value_compl (μ : CutProbability X) {s : Set X} (hs : MeasurableSet s)
    (hm : ∀ x : X, x ∈ s ∨ x ∉ s) :
    μ.1.value sᶜ hs.compl = BracketedReal.ofBase (1 : ConstructiveRational) - μ.1.value s hs :=
  (μ.1.value_compl_eq_sub hs hm).trans (congrArg (fun r => r - μ.1.value s hs) μ.2)

end CutProbability

end PhiMeans.ChoiceFree
