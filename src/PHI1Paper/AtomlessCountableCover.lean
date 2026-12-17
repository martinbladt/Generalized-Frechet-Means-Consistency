module

public import PHI1Paper.Native.ChoiceFreeCutMeasureLimitsOfEM

@[expose] public section

/-! # The countable-cover obstruction for atomless probabilities

Countability is expressed by existence of an injection into the natural
numbers. No enumerations of a countable family of countable sets are selected.
This is the elementary measure-theoretic implication used in the manuscript's
foundational boundary discussion, not a construction of a model of ZF.
-/

namespace PhiMeans.ChoiceFree.MeasureBoundary

open Set

variable {X : Type*} [MeasurableSpace X]

def CountableByInjection (A : Set X) : Prop :=
  ∃ f : A → ℕ, Function.Injective f

theorem countable_null_union (em : ∀ P : Prop, P ∨ ¬P)
    (μ : CutMeasure X) (A : ℕ → Set X)
    (hA : ∀ n, MeasurableSet (A n)) (h0 : ∀ n, μ.value (A n) (hA n)=0) :
    μ.value (⋃ n, A n) (MeasurableSpace.measurableSet_iUnion _ A hA)=0 := by
  apply le_antisymm
  · apply MeasureUniqueness.value_iUnion_le_of_partialSum_le_em em μ A hA
    intro n
    have hz : partialSum (fun k => μ.value (A k) (hA k)) n=0 := by
      induction n with
      | zero => rfl
      | succ n ih => rw [partialSum,ih,h0,add_zero]
    exact hz.le
  · exact μ.nonnegative _ _

theorem countable_set_measurable_null (em : ∀ P : Prop, P ∨ ¬P)
    (μ : CutMeasure X) (hs : ∀ x : X, MeasurableSet ({x} : Set X))
    (h0 : ∀ x : X, μ.value {x} (hs x)=0)
    (A : Set X) (hcount : CountableByInjection A) :
    ∃ hA : MeasurableSet A, μ.value A hA=0 := by
  obtain ⟨f,hf⟩ := hcount
  let E : ℕ → Set X := fun n => {x | ∃ hx : x ∈ A, f ⟨x,hx⟩=n}
  have hevent (n : ℕ) : ∃ hE : MeasurableSet (E n), μ.value (E n) hE=0 := by
    rcases em (∃ x, x ∈ E n) with h | h
    · obtain ⟨x,hx,hfx⟩ := h
      have heq : E n={x} := by
        apply Set.ext
        intro y
        constructor
        · rintro ⟨hy,hfy⟩
          have he : (⟨y,hy⟩ : A)=⟨x,hx⟩ := hf (hfy.trans hfx.symm)
          exact congrArg Subtype.val he
        · intro hy
          change y=x at hy
          subst y
          exact ⟨hx,hfx⟩
      have hm : MeasurableSet (E n) := heq.symm ▸ hs x
      exact ⟨hm,(μ.value_congr heq hm (hs x)).trans (h0 x)⟩
    · have heq : E n=∅ := Set.ext (fun x =>
        ⟨fun hx => False.elim (h ⟨x,hx⟩),fun hx => False.elim hx⟩)
      have hm : MeasurableSet (E n) := heq.symm ▸ MeasurableSet.empty
      exact ⟨hm,(μ.value_congr heq hm MeasurableSet.empty).trans μ.value_empty⟩
  have hm (n : ℕ) : MeasurableSet (E n) := (hevent n).elim (fun h _ => h)
  have hz (n : ℕ) : μ.value (E n) (hm n)=0 := by
    obtain ⟨h,hh⟩ := hevent n
    exact hh
  have heq : (⋃ n, E n)=A := by
    apply Set.ext
    intro x
    constructor
    · intro hx
      obtain ⟨n,hx,hf⟩ := Set.mem_iUnion.mp hx
      exact hx
    · intro hx
      exact Set.mem_iUnion.mpr ⟨f ⟨x,hx⟩,hx,rfl⟩
  have hU := MeasurableSpace.measurableSet_iUnion _ E hm
  have hA : MeasurableSet A := heq ▸ hU
  exact ⟨hA,(μ.value_congr heq hU hA).symm.trans (countable_null_union em μ E hm hz)⟩

theorem total_zero_of_countable_union_of_countable (em : ∀ P : Prop, P ∨ ¬P)
    (μ : CutMeasure X) (hs : ∀ x : X, MeasurableSet ({x} : Set X))
    (h0 : ∀ x : X, μ.value {x} (hs x)=0)
    (A : ℕ → Set X) (hcount : ∀ n, CountableByInjection (A n))
    (hcover : ∀ x : X, ∃ n, x ∈ A n) : μ.total=0 := by
  have hA (n : ℕ) : MeasurableSet (A n) :=
    (countable_set_measurable_null em μ hs h0 (A n) (hcount n)).elim (fun h _ => h)
  have hz (n : ℕ) : μ.value (A n) (hA n)=0 := by
    obtain ⟨h,hh⟩ := countable_set_measurable_null em μ hs h0 (A n) (hcount n)
    exact hh
  have heq : (⋃ n, A n)=univ := by
    apply Set.ext
    intro x
    exact ⟨fun _ => trivial,fun _ => Set.mem_iUnion.mpr (hcover x)⟩
  have hU := MeasurableSpace.measurableSet_iUnion _ A hA
  exact (μ.value_congr heq hU measurableSet_univ).symm.trans
    (countable_null_union em μ A hA hz)

theorem no_atomless_probability_of_countable_union_of_countable
    (em : ∀ P : Prop, P ∨ ¬P)
    (hs : ∀ x : X, MeasurableSet ({x} : Set X))
    (A : ℕ → Set X) (hcount : ∀ n, CountableByInjection (A n))
    (hcover : ∀ x : X, ∃ n, x ∈ A n) :
    ¬∃ μ : CutMeasure X, μ.total=BracketedReal.ofBase (1 : ConstructiveRational) ∧
      ∀ x : X, μ.value {x} (hs x)=0 := by
  rintro ⟨μ,ht,h0⟩
  have hz := total_zero_of_countable_union_of_countable em μ hs h0 A hcount hcover
  have h : BracketedReal.ofBase (1 : ConstructiveRational)=(0 : CutReal) := ht.symm.trans hz
  exact ConstructiveRational.one_ne_zero (BracketedReal.ofBase_injective h)

end PhiMeans.ChoiceFree.MeasureBoundary
