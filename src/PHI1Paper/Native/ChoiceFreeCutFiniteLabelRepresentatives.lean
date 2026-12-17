module

public import PhiMeans.ChoiceFreeCore
@[expose] public section

/-! # Finite selection inside a proposition
UNVERIFIED CANDIDATE. This is the finite representative step for quantized
loss values. Neither a data-valued choice of representatives nor a sequence
of such finite lists is claimed. -/
namespace PhiMeans.ChoiceFree

/-- For one finite list of labels, obtain a finite list of actual active
parameters meeting every inhabited labeled class. The classes may overlap. -/
theorem exists_finite_label_representatives {I Θ : Type*}
    (em : ∀ P : Prop, P ∨ ¬ P) (labels : List I) (active : Set Θ)
    (R : I → Θ → Prop) :
    ∃ L : List {t : Θ // t ∈ active}, ∀ i ∈ labels,
      (∃ t ∈ active, R i t) → ∃ t ∈ L, R i t.val := by
  induction labels with
  | nil =>
    refine ⟨[], ?_⟩
    intro i hi
    exact (List.not_mem_nil hi).elim
  | cons i labels ih =>
    obtain ⟨L,hL⟩ := ih
    rcases em (∃ t ∈ active, R i t) with h | h
    · obtain ⟨t,ht,hR⟩ := h
      let u : {t : Θ // t ∈ active} := ⟨t,ht⟩
      refine ⟨u :: L, ?_⟩
      intro j hj hw
      rcases List.mem_cons.mp hj with he | hj
      · subst j
        exact ⟨u,List.mem_cons.mpr (Or.inl rfl),hR⟩
      · obtain ⟨v,hv,hvR⟩ := hL j hj hw
        exact ⟨v,List.mem_cons.mpr (Or.inr hv),hvR⟩
    · refine ⟨L, ?_⟩
      intro j hj hw
      rcases List.mem_cons.mp hj with he | hj
      · subst j
        exact (h hw).elim
      · exact hL j hj hw

/-- A finite family of labels with a uniformly valid same-label error
relation gives a finite approximation by actual members of the family. -/
theorem exists_finite_approximation_of_labels {I Θ : Type*}
    (em : ∀ P : Prop, P ∨ ¬ P) (labels : List I) (active : Set Θ)
    (R : I → Θ → Prop) (close : Θ → Θ → Prop)
    (hcover : ∀ t ∈ active, ∃ i ∈ labels, R i t)
    (hclose : ∀ i s t, s ∈ active → t ∈ active → R i s → R i t → close s t) :
    ∃ L : List {t : Θ // t ∈ active},
      ∀ s ∈ active, ∃ t ∈ L, close s t.val := by
  obtain ⟨L,hL⟩ := exists_finite_label_representatives em labels active R
  refine ⟨L, ?_⟩
  intro s hs
  obtain ⟨i,hi,hR⟩ := hcover s hs
  obtain ⟨t,ht,htR⟩ := hL i hi ⟨s,hs,hR⟩
  exact ⟨t,ht,hclose i s t.val hs t.property hR htR⟩

end PhiMeans.ChoiceFree
