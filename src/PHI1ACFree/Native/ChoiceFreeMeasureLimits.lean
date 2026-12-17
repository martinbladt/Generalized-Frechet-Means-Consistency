module

public import PHI1ACFree.Native.ChoiceFreeFiniteMeasure
@[expose] public section

/-! # Countable subadditivity and first Borel–Cantelli without Choice

A finite union of decidable events is decidable. Removing these finite unions gives a
disjoint sequence with the same union. A literal limsup statement also needs enough
membership information to obtain measurability and compare its measure with each tail.
-/

open Set

namespace PhiMeans.ChoiceFree

variable {X R : Type*}

private def initialUnion (f : ℕ → Set X) : ℕ → Set X
  | 0 => ∅
  | n + 1 => initialUnion f n ∪ f n

private theorem mem_initialUnion {f : ℕ → Set X} {x : X} {n : ℕ} :
    x ∈ initialUnion f n ↔ ∃ k < n, x ∈ f k := by
  induction n with
  | zero =>
    exact ⟨fun h => False.elim h, fun ⟨k, hk, _⟩ => (Nat.not_lt_zero k hk).elim⟩
  | succ n ih =>
    constructor
    · rintro (hprev | hn)
      · obtain ⟨k, hk, hx⟩ := ih.mp hprev
        exact ⟨k, Nat.lt_succ_of_lt hk, hx⟩
      · exact ⟨n, Nat.lt_succ_self n, hn⟩
    · rintro ⟨k, hk, hx⟩
      rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hk) with hlt | rfl
      · exact Or.inl (ih.mpr ⟨k, hlt, hx⟩)
      · exact Or.inr hx

private theorem measurable_initialUnion [MeasurableSpace X] {f : ℕ → Set X}
    (hf : ∀ n, MeasurableSet (f n)) (n : ℕ) : MeasurableSet (initialUnion f n) := by
  induction n with
  | zero => exact MeasurableSet.empty
  | succ n ih => exact measurableSet_union ih (hf n)

private def decideInitialUnion {f : ℕ → Set X} (d : ∀ n (x : X), Decidable (x ∈ f n))
    (x : X) : ∀ n : ℕ, Decidable (x ∈ initialUnion f n)
  | 0 => isFalse (fun h => h)
  | n + 1 =>
    letI : Decidable (x ∈ initialUnion f n) := decideInitialUnion d x n
    letI : Decidable (x ∈ f n) := d n x
    inferInstanceAs (Decidable ((x ∈ initialUnion f n) ∨ (x ∈ f n)))

private theorem splitOfDecidable {p : Prop} (d : Decidable p) : p ∨ ¬ p :=
  match d with
  | isTrue h => Or.inl h
  | isFalse h => Or.inr h

private theorem stableOfDecidable {p : Prop} (d : Decidable p) (h : ¬¬ p) : p :=
  (splitOfDecidable d).elim id (fun hn => (h hn).elim)

private def disjointEvent (f : ℕ → Set X) (n : ℕ) : Set X :=
  f n \ initialUnion f n

private def decideDisjointEvent {f : ℕ → Set X} (d : ∀ n (x : X), Decidable (x ∈ f n))
    (n : ℕ) (x : X) : Decidable (x ∈ disjointEvent f n) :=
  letI : Decidable (x ∈ initialUnion f n) := decideInitialUnion d x n
  letI : Decidable (x ∈ f n) := d n x
  inferInstanceAs (Decidable ((x ∈ f n) ∧ ¬ (x ∈ initialUnion f n)))

private theorem measurable_disjointEvent [MeasurableSpace X] {f : ℕ → Set X}
    (hf : ∀ n, MeasurableSet (f n)) (d : ∀ n (x : X), Decidable (x ∈ f n)) (n : ℕ) :
    MeasurableSet (disjointEvent f n) :=
  measurableSet_diff_of_stable (measurable_initialUnion hf n) (hf n)
    (fun x => stableOfDecidable (d n x))

private theorem pairwise_disjointEvent (f : ℕ → Set X) :
    Pairwise (fun i j => DisjointEvents (disjointEvent f i) (disjointEvent f j)) := by
  intro i j hij x hi hj
  rcases Nat.lt_trichotomy i j with hlt | he | hgt
  · exact hj.2 (mem_initialUnion.mpr ⟨i, hlt, hi.1⟩)
  · exact hij he
  · exact hi.2 (mem_initialUnion.mpr ⟨j, hgt, hj.1⟩)

private theorem iUnion_disjointEvent {f : ℕ → Set X}
    (d : ∀ n (x : X), Decidable (x ∈ f n)) : (⋃ n, disjointEvent f n) = ⋃ n, f n := by
  apply Set.ext
  intro x
  have hex (n : ℕ) : x ∈ initialUnion f n → ∃ k < n, x ∈ disjointEvent f k := by
    induction n with
    | zero => exact fun h => False.elim h
    | succ n ih =>
      rintro (hprev | hn)
      · obtain ⟨k, hk, hx⟩ := ih hprev
        exact ⟨k, Nat.lt_succ_of_lt hk, hx⟩
      · rcases splitOfDecidable (decideInitialUnion d x n) with hprev | hnew
        · obtain ⟨k, hk, hx⟩ := ih hprev
          exact ⟨k, Nat.lt_succ_of_lt hk, hx⟩
        · exact ⟨n, Nat.lt_succ_self n, ⟨hn, hnew⟩⟩
  constructor
  · intro hx
    obtain ⟨n, hn⟩ := Set.mem_iUnion.mp hx
    exact Set.mem_iUnion.mpr ⟨n, hn.1⟩
  · intro hx
    obtain ⟨n, hn⟩ := Set.mem_iUnion.mp hx
    obtain ⟨k, _, hk⟩ := hex (n + 1) (Or.inr hn)
    exact Set.mem_iUnion.mpr ⟨k, hk⟩

namespace FiniteOrderedMeasure

variable [MeasurableSpace X] [AddCommMonoid R] [PartialOrder R] [IsOrderedAddMonoid R]

/-- Every common upper bound for the partial sums of event masses bounds the union mass. -/
theorem value_iUnion_le_of_partialSum_le (μ : FiniteOrderedMeasure X R) (f : ℕ → Set X)
    (hf : ∀ n, MeasurableSet (f n)) (d : ∀ n (x : X), Decidable (x ∈ f n)) {B : R}
    (hB : ∀ n, partialSum (fun k => μ.value (f k) (hf k)) n ≤ B) :
    μ.value (⋃ n, f n) (MeasurableSpace.measurableSet_iUnion _ f hf) ≤ B := by
  let g := disjointEvent f
  let hg := measurable_disjointEvent hf d
  have hterm (n : ℕ) : μ.value (g n) (hg n) ≤ μ.value (f n) (hf n) :=
    μ.value_le_of_subset (hg n) (hf n) (fun _ hx => hx.1)
      (fun x _ => splitOfDecidable (decideDisjointEvent d n x))
      (fun x => stableOfDecidable (d n x))
  have hpartial (n : ℕ) :
      partialSum (fun k => μ.value (g k) (hg k)) n ≤
        partialSum (fun k => μ.value (f k) (hf k)) n := by
    induction n with
    | zero => exact le_rfl
    | succ n ih =>
      simp only [partialSum]
      exact add_le_add ih (hterm n)
  have hLUB := μ.countablyAdditive g (pairwise_disjointEvent f) hg
  have hle : μ.value (⋃ n, g n) (MeasurableSpace.measurableSet_iUnion _ g hg) ≤ B := by
    apply hLUB.2
    rintro _ ⟨n, rfl⟩
    exact (hpartial n).trans (hB n)
  exact (μ.value_congr (iUnion_disjointEvent d).symm _ _).trans_le hle

end FiniteOrderedMeasure

/-- An outcome lies in infinitely many events if it lies in every tail union. -/
def infinitelyOftenEvent (f : ℕ → Set X) : Set X :=
  {x | ∀ N : ℕ, x ∈ ⋃ n : ℕ, f (N + n)}

theorem measurableSet_infinitelyOftenEvent [MeasurableSpace X] {f : ℕ → Set X}
    (hf : ∀ n, MeasurableSet (f n))
    (d : ∀ s : Set X, MeasurableSet s → ∀ x : X, Decidable (x ∈ s)) :
    MeasurableSet (infinitelyOftenEvent f) := by
  let tail (N : ℕ) := ⋃ n : ℕ, f (N + n)
  have ht (N : ℕ) : MeasurableSet (tail N) :=
    MeasurableSpace.measurableSet_iUnion _ _ (fun n => hf (N + n))
  have he : infinitelyOftenEvent f = (⋃ N : ℕ, (tail N)ᶜ)ᶜ := by
    apply Set.ext
    intro x
    constructor
    · intro hx h
      change ∀ N : ℕ, x ∈ tail N at hx
      obtain ⟨N, hN⟩ := Set.mem_iUnion.mp h
      exact hN (hx N)
    · intro hx
      change ∀ N : ℕ, x ∈ tail N
      intro N
      exact stableOfDecidable (d (tail N) (ht N) x)
        (fun h => hx (Set.mem_iUnion.mpr ⟨N, h⟩))
  rw [he]
  have hu : MeasurableSet (⋃ N : ℕ, (tail N)ᶜ) :=
    MeasurableSpace.measurableSet_iUnion _ _ (fun N => (ht N).compl)
  exact hu.compl

/-- Outside the infinitely-often event, an outcome eventually avoids every event in the sequence.
Here the supplied membership decisions apply to the tail unions and to the union of their
complements. -/
theorem eventually_not_mem_of_not_mem_infinitelyOftenEvent [MeasurableSpace X]
    {f : ℕ → Set X} (hf : ∀ n, MeasurableSet (f n))
    (d : ∀ s : Set X, MeasurableSet s → ∀ x : X, Decidable (x ∈ s))
    {x : X} (hx : x ∉ infinitelyOftenEvent f) :
    ∃ N : ℕ, ∀ n ≥ N, x ∉ f n := by
  let tail (N : ℕ) := ⋃ k : ℕ, f (N + k)
  have ht (N : ℕ) : MeasurableSet (tail N) :=
    MeasurableSpace.measurableSet_iUnion _ _ (fun k => hf (N + k))
  let good := ⋃ N : ℕ, (tail N)ᶜ
  have hg : MeasurableSet good :=
    MeasurableSpace.measurableSet_iUnion _ _ (fun N => (ht N).compl)
  have hgood : x ∈ good := stableOfDecidable (d good hg x) (fun h => hx
    (fun N => stableOfDecidable (d (tail N) (ht N) x) (fun hn => h (Set.mem_iUnion.mpr ⟨N, hn⟩))))
  obtain ⟨N, hN⟩ := Set.mem_iUnion.mp hgood
  refine ⟨N, fun n hn hbad => hN (Set.mem_iUnion.mpr ⟨n - N, ?_⟩)⟩
  simpa only [Nat.add_sub_of_le hn] using hbad

/-- First Borel–Cantelli for cut-valued measures. Every sufficiently late tail has partial sums
bounded by any prescribed positive base tolerance. Membership decisions on measurable events
suffice for the literal infinitely-often event to be measurable. -/
theorem first_borelCantelli [MeasurableSpace X] (μ : CutMeasure X) (f : ℕ → Set X)
    (hf : ∀ n, MeasurableSet (f n))
    (d : ∀ s : Set X, MeasurableSet s → ∀ x : X, Decidable (x ∈ s))
    (hsmall : ∀ ε : ConstructiveRational, 0 < ε → ∃ N : ℕ, ∀ n : ℕ,
      partialSum (fun k => μ.value (f (N + k)) (hf (N + k))) n ≤ BracketedReal.ofBase ε) :
    μ.value (infinitelyOftenEvent f) (measurableSet_infinitelyOftenEvent hf d) = 0 := by
  let E := infinitelyOftenEvent f
  let hE : MeasurableSet E := measurableSet_infinitelyOftenEvent hf d
  let mass := μ.value E hE
  have hbound (ε : ConstructiveRational) (hε : 0 < ε) : mass ≤ BracketedReal.ofBase ε := by
    obtain ⟨N, hN⟩ := hsmall ε hε
    let tail := ⋃ n : ℕ, f (N + n)
    let ht : MeasurableSet tail := MeasurableSpace.measurableSet_iUnion _ _ (fun n => hf (N + n))
    calc
      mass ≤ μ.value tail ht :=
        μ.value_le_of_subset hE ht (fun x hx => (show ∀ N : ℕ, x ∈ ⋃ n : ℕ, f (N + n) from hx) N)
          (fun x _ => splitOfDecidable (d E hE x)) (fun x => stableOfDecidable (d tail ht x))
      _ ≤ BracketedReal.ofBase ε :=
        μ.value_iUnion_le_of_partialSum_le (fun n => f (N + n)) (fun n => hf (N + n))
          (fun n x => d _ (hf (N + n)) x) hN
  refine le_antisymm ?_ (μ.nonnegative E hE)
  intro q hq
  change q < (0 : ConstructiveRational)
  by_cases h : q < 0
  · exact h
  · obtain ⟨r, hqr, hr⟩ := mass.rounded hq
    have hr0 : 0 < r := (le_of_not_gt h).trans_lt hqr
    exact (lt_irrefl r ((hbound r hr0) r hr)).elim

theorem partialSum_shift_add [AddCommMonoid R] (f : ℕ → R) (N n : ℕ) :
    partialSum (fun k => f (N + k)) n + partialSum f N = partialSum f (N + n) := by
  induction n with
  | zero => simp only [partialSum, zero_add, Nat.add_zero]
  | succ n ih =>
    calc
      _ = (partialSum (fun k => f (N + k)) n + f (N + n)) + partialSum f N := rfl
      _ = (partialSum (fun k => f (N + k)) n + partialSum f N) + f (N + n) := by ac_rfl
      _ = partialSum f (N + n) + f (N + n) := by rw [ih]
      _ = _ := rfl

/-- First Borel–Cantelli for Cauchy partial sums of event probabilities. -/
theorem first_borelCantelli_of_cauchy [MeasurableSpace X] (μ : CutMeasure X) (f : ℕ → Set X)
    (hf : ∀ n, MeasurableSet (f n))
    (d : ∀ s : Set X, MeasurableSet s → ∀ x : X, Decidable (x ∈ s))
    (hsum : BracketedReal.IsCutCauchy (partialSum (fun n => μ.value (f n) (hf n)))) :
    μ.value (infinitelyOftenEvent f) (measurableSet_infinitelyOftenEvent hf d) = 0 := by
  apply first_borelCantelli μ f hf d
  let a (n : ℕ) := μ.value (f n) (hf n)
  intro ε hε
  obtain ⟨N, hN⟩ := hsum ε hε
  refine ⟨N, fun n => ?_⟩
  have hc : partialSum a (N + n) ≤ partialSum a N + BracketedReal.ofBase ε :=
    hN (N + n) (Nat.le_add_right N n) N le_rfl
  rw [← partialSum_shift_add a N n, add_comm (partialSum a N) (BracketedReal.ofBase ε)] at hc
  have hp := IsOrderedAddMonoid.add_le_add_left _ _ hc (-partialSum a N)
  simpa only [add_assoc, add_neg_cancel, add_zero] using hp

end PhiMeans.ChoiceFree
