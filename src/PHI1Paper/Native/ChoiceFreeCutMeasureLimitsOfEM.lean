module

public import PHI1Paper.Native.ChoiceFreeCutCanonicalNullEvents
public import PHI1ACFree.Native.ChoiceFreeMeasureLimits
@[expose] public section

/-! # Countable subadditivity and Borel--Cantelli from propositional EM

UNVERIFIED CANDIDATE. This is a proposition-only adapter of the verified
`ChoiceFreeMeasureLimits` API. It uses the canonical disjointization from
`ChoiceFreeCutMeasurePiLambda`, not a function returning `Decidable` for
all measurable events. -/
namespace PhiMeans.ChoiceFree.MeasureUniqueness

open Set BracketedReal
set_option autoImplicit false
variable {X R : Type*} [MeasurableSpace X] [AddCommMonoid R]
  [PartialOrder R] [IsOrderedAddMonoid R]

/-- Countable subadditivity in finite-prefix form, with no membership
    decision data. -/
theorem value_iUnion_le_of_partialSum_le_em (em : ∀ P : Prop, P ∨ ¬ P)
    (μ : FiniteOrderedMeasure X R) (E : ℕ → Set X) (hE : ∀ n, MeasurableSet (E n))
    {B : R} (hB : ∀ n, partialSum (fun k => μ.value (E k) (hE k)) n ≤ B) :
    μ.value (⋃ n, E n) (MeasurableSpace.measurableSet_iUnion _ E hE) ≤ B := by
  let F := disjointPiece E
  let hF := measurable_disjointPiece em E hE
  have hterm (n : ℕ) : μ.value (F n) (hF n) ≤ μ.value (E n) (hE n) :=
    value_le_subset_em em μ (hF n) (hE n) (fun _ hx => hx.1)
  have hp (n : ℕ) : partialSum (fun k => μ.value (F k) (hF k)) n ≤
      partialSum (fun k => μ.value (E k) (hE k)) n := by
    induction n with
    | zero => exact _root_.le_rfl
    | succ n ih =>
      simp only [partialSum]
      exact _root_.add_le_add ih (hterm n)
  have hL := μ.countablyAdditive F (disjointPiece_pairwise E) hF
  have hle : μ.value (⋃ n, F n) (MeasurableSpace.measurableSet_iUnion _ F hF) ≤ B := by
    apply hL.2
    rintro _ ⟨n,rfl⟩
    exact (hp n).trans (hB n)
  exact (μ.value_congr (iUnion_disjointPiece em E).symm _ _).trans_le hle

/-- Finite union of two null events, without event decisions. -/
theorem value_union_zero_of_em (em : ∀ P : Prop, P ∨ ¬ P)
    (μ : FiniteOrderedMeasure X R) {E F : Set X}
    (hE : MeasurableSet E) (hF : MeasurableSet F)
    (h0E : μ.value E hE = 0) (h0F : μ.value F hF = 0) :
    μ.value (E ∪ F) (measurableSet_union hE hF) = 0 := by
  let D := F \ E
  let hD : MeasurableSet D := measurableSet_diff_of_stable hE hF
    (fun x hh => (em (x ∈ F)).elim id (fun hn => (hh hn).elim))
  have h0D : μ.value D hD = 0 :=
    _root_.le_antisymm ((value_le_subset_em em μ hD hF (fun _ hx => hx.1)).trans_eq h0F)
      (μ.nonnegative _ _)
  have he : E ∪ D = E ∪ F := by
    apply Set.ext
    intro x
    constructor
    · rintro (hx | hx)
      · exact Or.inl hx
      · exact Or.inr hx.1
    · rintro (hx | hx)
      · exact Or.inl hx
      · exact (em (x ∈ E)).elim Or.inl (fun hn => Or.inr ⟨hx,hn⟩)
  have h := μ.value_union_of_disjoint hE hD (fun _ hx hy => hy.2 hx)
  rw [h0E,h0D,_root_.add_zero] at h
  exact (μ.value_congr he _ _).symm.trans h

/-- The canonical limsup is measurable under proposition-level excluded
    middle; no `DecidablePred` value is extracted. -/
theorem measurable_infinitelyOften_of_em (em : ∀ P : Prop, P ∨ ¬ P)
    (E : ℕ → Set X) (hE : ∀ n, MeasurableSet (E n)) :
    MeasurableSet (infinitelyOftenEvent E) := by
  let tail (N : ℕ) := ⋃ k : ℕ, E (N+k)
  have ht (N : ℕ) : MeasurableSet (tail N) :=
    MeasurableSpace.measurableSet_iUnion _ _ (fun k => hE (N+k))
  have he : infinitelyOftenEvent E = (⋃ N : ℕ, (tail N)ᶜ)ᶜ := by
    apply Set.ext
    intro x
    constructor
    · intro hx h
      obtain ⟨N,hN⟩ := Set.mem_iUnion.mp h
      exact hN (hx N)
    · intro hx N
      rcases em (x ∈ tail N) with h | h
      · exact h
      · exact (hx (Set.mem_iUnion.mpr ⟨N,h⟩)).elim
  have hUnion : MeasurableSet (⋃ N : ℕ, (tail N)ᶜ) :=
    MeasurableSpace.measurableSet_iUnion _ _ (fun N => (ht N).compl)
  rw [he]
  exact MeasurableSet.compl hUnion

/-- An outcome outside a limsup has one eventual avoidance index. -/
theorem eventually_not_mem_infinitelyOften_of_em (em : ∀ P : Prop, P ∨ ¬ P)
    (E : ℕ → Set X) {x : X} (hx : x ∉ infinitelyOftenEvent E) :
    ∃ N : ℕ, ∀ n ≥ N, x ∉ E n := by
  let tail (N : ℕ) := ⋃ k : ℕ, E (N+k)
  rcases em (∃ N : ℕ, x ∉ tail N) with h | h
  · obtain ⟨N,hN⟩ := h
    refine ⟨N,fun n hn he => hN (Set.mem_iUnion.mpr ⟨n-N,?_⟩)⟩
    simpa only [Nat.add_sub_of_le hn] using he
  · apply (hx (fun N => ?_)).elim
    rcases em (x ∈ tail N) with hN | hN
    · exact hN
    · exact (h ⟨N,hN⟩).elim

/-- Borel--Cantelli with the usual tail-prefix bound and no data-valued
    decision procedure. The event sequence itself is supplied. -/
theorem first_borelCantelli_of_em (em : ∀ P : Prop, P ∨ ¬ P)
    (μ : CutMeasure X) (E : ℕ → Set X) (hE : ∀ n, MeasurableSet (E n))
    (hsmall : ∀ ε : ConstructiveRational, 0 < ε → ∃ N : ℕ, ∀ n : ℕ,
      partialSum (fun k => μ.value (E (N+k)) (hE (N+k))) n ≤ ofBase ε) :
    μ.value (infinitelyOftenEvent E) (measurable_infinitelyOften_of_em em E hE) = 0 := by
  let S := infinitelyOftenEvent E
  let hS := measurable_infinitelyOften_of_em em E hE
  let mass := μ.value S hS
  have hbound (ε : ConstructiveRational) (hε : 0 < ε) : mass ≤ ofBase ε := by
    obtain ⟨N,hN⟩ := hsmall ε hε
    let tail := ⋃ k : ℕ, E (N+k)
    let ht : MeasurableSet tail := MeasurableSpace.measurableSet_iUnion _ _ (fun k => hE (N+k))
    exact (value_le_subset_em em μ hS ht (fun x hx =>
      (show ∀ N : ℕ, x ∈ ⋃ k : ℕ, E (N+k) from hx) N)).trans
      (value_iUnion_le_of_partialSum_le_em em μ (fun k => E (N+k)) (fun k => hE (N+k)) hN)
  refine BracketedReal.le_antisymm ?_ (μ.nonnegative S hS)
  intro q hq
  change q < (0 : ConstructiveRational)
  by_cases h : q < 0
  · exact h
  · obtain ⟨r,hqr,hr⟩ := mass.rounded hq
    have hr0 : 0 < r := (le_of_not_gt h).trans_lt hqr
    exact (lt_irrefl r ((hbound r hr0) r hr)).elim

end PhiMeans.ChoiceFree.MeasureUniqueness
