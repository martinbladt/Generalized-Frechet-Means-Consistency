module

public import PHI1Paper.Native.ChoiceFreeCutMeasurePiLambda
@[expose] public section

/-! # Canonical null events and the countable-union obstruction
UNVERIFIED CANDIDATE. Propositional EM suffices for disjointization. No
function selecting a null cover or a countable-set enumeration is used.
-/
namespace PhiMeans.ChoiceFree.MeasureUniqueness

open Set
set_option autoImplicit false
variable {X R : Type*} [MeasurableSpace X] [AddCommMonoid R]
  [PartialOrder R] [IsOrderedAddMonoid R]

private theorem stable (em : ∀ P : Prop, P ∨ ¬ P) {P : Prop} (h : ¬¬ P) : P :=
  (em P).elim id (fun hn => (h hn).elim)

theorem measurable_prefixUnion (E : ℕ → Set X) (hE : ∀ n, MeasurableSet (E n)) :
    ∀ n, MeasurableSet (prefixUnion E n)
  | 0 => MeasurableSet.empty
  | n+1 => measurableSet_union (measurable_prefixUnion E hE n) (hE n)

theorem measurable_disjointPiece (em : ∀ P : Prop, P ∨ ¬ P)
    (E : ℕ → Set X) (hE : ∀ n, MeasurableSet (E n)) (n : ℕ) :
    MeasurableSet (disjointPiece E n) :=
  measurableSet_diff_of_stable (measurable_prefixUnion E hE n) (hE n)
    (fun _ => stable em)

theorem value_le_subset_em (em : ∀ P : Prop, P ∨ ¬ P)
    (μ : FiniteOrderedMeasure X R) {E F : Set X}
    (hE : MeasurableSet E) (hF : MeasurableSet F) (hSub : E ⊆ F) :
    μ.value E hE ≤ μ.value F hF :=
  μ.value_le_of_subset hE hF hSub (fun x _ => em (x ∈ E)) (fun _ => stable em)

/-- An explicitly supplied sequence of measurable null events has null union.
Unlike the older decidable-event interface this needs no DecidablePred data. -/
theorem value_iUnion_zero_of_em (em : ∀ P : Prop, P ∨ ¬ P)
    (μ : FiniteOrderedMeasure X R) (E : ℕ → Set X) (hE : ∀ n, MeasurableSet (E n))
    (hZ : ∀ n, μ.value (E n) (hE n) = 0) :
    μ.value (⋃ n, E n) (MeasurableSpace.measurableSet_iUnion _ E hE) = 0 := by
  let F := disjointPiece E
  let hF := measurable_disjointPiece em E hE
  have hZero (n : ℕ) : μ.value (F n) (hF n) = 0 := by
    apply le_antisymm _ (μ.nonnegative _ _)
    exact (value_le_subset_em em μ (hF n) (hE n) (fun _ hx => hx.1)).trans_eq (hZ n)
  have hs : ∀ n, partialSum (fun i => μ.value (F i) (hF i)) n = 0 := by
    intro n
    induction n with
    | zero => rfl
    | succ n ih => rw [partialSum,ih,hZero,_root_.add_zero]
  have hL := μ.countablyAdditive F (disjointPiece_pairwise E) hF
  have hU : μ.value (⋃ n, F n) (MeasurableSpace.measurableSet_iUnion _ F hF) = 0 := by
    apply le_antisymm _ (μ.nonnegative _ _)
    apply hL.2
    rintro _ ⟨n,rfl⟩
    exact (hs n).le
  exact (μ.value_congr (iUnion_disjointPiece em E) _ _).symm.trans hU

/-- If the failure events are canonical and measurable, a separate
existential null cover at each accuracy is enough. We never choose a
sequence of covers. -/
theorem canonicalNullUnion_of_pointwise_nullCover (em : ∀ P : Prop, P ∨ ¬ P)
    (μ : FiniteOrderedMeasure X R) (B : ℕ → Set X) (hB : ∀ n, MeasurableSet (B n))
    (hCover : ∀ n, ∃ E : Set X, ∃ hE : MeasurableSet E,
      μ.value E hE = 0 ∧ B n ⊆ E) :
    μ.value (⋃ n, B n) (MeasurableSpace.measurableSet_iUnion _ B hB) = 0 := by
  apply value_iUnion_zero_of_em em μ B hB
  intro n
  obtain ⟨E,hE,hZero,hSub⟩ := hCover n
  exact le_antisymm ((value_le_subset_em em μ (hB n) hE hSub).trans_eq hZero)
    (μ.nonnegative _ _)

/-- A countable union of countable sets is incompatible with a nonzero
finite diffuse measure if it exhausts the whole carrier. The enumerations
are only existential, separately for each set; this theorem does not
assume their simultaneous availability. -/
theorem total_eq_zero_of_countable_union_countable (em : ∀ P : Prop, P ∨ ¬ P)
    (μ : FiniteOrderedMeasure X R)
    (hSingle : ∀ x : X, MeasurableSet ({x} : Set X))
    (hAtom : ∀ x : X, μ.value {x} (hSingle x) = 0)
    (E : ℕ → Set X)
    (hCount : ∀ n, E n = ∅ ∨ ∃ f : ℕ → X, E n = ⋃ i, ({f i} : Set X))
    (hAll : (⋃ n, E n) = (univ : Set X)) : μ.total = 0 := by
  have hE (n : ℕ) : MeasurableSet (E n) := by
    rcases hCount n with h | ⟨f,h⟩
    · exact h.symm ▸ MeasurableSet.empty
    · exact h.symm ▸ MeasurableSpace.measurableSet_iUnion _ _ (fun i => hSingle (f i))
  have hZero (n : ℕ) : μ.value (E n) (hE n) = 0 := by
    rcases hCount n with h | ⟨f,h⟩
    · exact (μ.value_congr h _ _).trans μ.value_empty
    · exact (μ.value_congr h _ _).trans
        (value_iUnion_zero_of_em em μ (fun i => {f i})
          (fun i => hSingle (f i)) (fun i => hAtom (f i)))
  exact (μ.value_congr hAll _ _).symm.trans (value_iUnion_zero_of_em em μ E hE hZero)

end PhiMeans.ChoiceFree.MeasureUniqueness
