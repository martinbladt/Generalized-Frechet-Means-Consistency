module

public import PHI1Paper.FiniteGramStabilizer

@[expose] public section

/-! # Orbit closure on the unprescribed unordered matrix entries

The orbit relation is an existential proposition with an actual group
witness.  Its closure is a subgroup; it has exactly the same free-pair
orbits and is idempotent.  A symmetric matrix with invariant prescribed
entries has the same prescribed invariance under a group and its closure.
-/

namespace PHI1Paper.FreePairOrbitClosure

variable {G I K : Type*} [Group G] [MulAction G I]

def SameOrbit (H : Subgroup G) (i j k l : I) : Prop :=
  ∃ g : G, g∈H ∧ ((g•i=k ∧ g•j=l) ∨ (g•i=l ∧ g•j=k))

theorem sameOrbit_refl (H : Subgroup G) (i j : I) : SameOrbit H i j i j :=
  ⟨1,H.one_mem,Or.inl ⟨one_smul _ _,one_smul _ _⟩⟩

theorem sameOrbit_symm (H : Subgroup G) {i j k l : I}
    (h : SameOrbit H i j k l) : SameOrbit H k l i j := by
  obtain ⟨g,hg,h⟩ := h
  refine ⟨g⁻¹,H.inv_mem hg,?_⟩
  rcases h with ⟨hi,hj⟩ | ⟨hi,hj⟩
  · exact Or.inl ⟨by rw [← hi,inv_smul_smul],by rw [← hj,inv_smul_smul]⟩
  · exact Or.inr ⟨by rw [← hj,inv_smul_smul],by rw [← hi,inv_smul_smul]⟩

theorem sameOrbit_trans (H : Subgroup G) {i j k l u v : I}
    (h₁ : SameOrbit H i j k l) (h₂ : SameOrbit H k l u v) :
    SameOrbit H i j u v := by
  obtain ⟨g,hg,h₁⟩ := h₁
  obtain ⟨h,hh,h₂⟩ := h₂
  refine ⟨h*g,H.mul_mem hh hg,?_⟩
  rcases h₁ with ⟨hgi,hgj⟩ | ⟨hgi,hgj⟩
  · rcases h₂ with ⟨hhk,hhl⟩ | ⟨hhk,hhl⟩
    · exact Or.inl ⟨by rw [mul_smul,hgi,hhk],by rw [mul_smul,hgj,hhl]⟩
    · exact Or.inr ⟨by rw [mul_smul,hgi,hhk],by rw [mul_smul,hgj,hhl]⟩
  · rcases h₂ with ⟨hhk,hhl⟩ | ⟨hhk,hhl⟩
    · exact Or.inr ⟨by rw [mul_smul,hgi,hhl],by rw [mul_smul,hgj,hhk]⟩
    · exact Or.inl ⟨by rw [mul_smul,hgi,hhl],by rw [mul_smul,hgj,hhk]⟩

theorem sameOrbit_swap_target (H : Subgroup G) {i j k l : I}
    (h : SameOrbit H i j k l) : SameOrbit H i j l k := by
  obtain ⟨g,hg,h⟩ := h
  exact ⟨g,hg,h.elim Or.inr Or.inl⟩

theorem sameOrbit_swap_source (H : Subgroup G) {i j k l : I}
    (h : SameOrbit H i j k l) : SameOrbit H j i k l :=
  sameOrbit_symm H (sameOrbit_swap_target H (sameOrbit_symm H h))

theorem sameOrbit_of_mem (H : Subgroup G) {g : G} (hg : g∈H) (i j : I) :
    SameOrbit H i j (g•i) (g•j) := ⟨g,hg,Or.inl ⟨rfl,rfl⟩⟩

def closure (F : I → I → Prop)
    (hF : ∀ g : G, ∀ i j, F (g•i) (g•j) ↔ F i j) (H : Subgroup G) : Subgroup G where
  carrier := fun g => ∀ i j, F i j → SameOrbit H i j (g•i) (g•j)
  one_mem' := by
    intro i j _
    simpa only [one_smul] using sameOrbit_refl H i j
  mul_mem' := by
    intro g h hg hh i j hij
    have h₁ := hh i j hij
    have h₂ := hg (h•i) (h•j) ((hF h i j).mpr hij)
    simpa only [mul_smul] using sameOrbit_trans H h₁ h₂
  inv_mem' := by
    intro g hg i j hij
    have hp : F (g⁻¹•i) (g⁻¹•j) := (hF g⁻¹ i j).mpr hij
    have h := hg (g⁻¹•i) (g⁻¹•j) hp
    simp only [smul_inv_smul] at h
    exact sameOrbit_symm H h

theorem le_closure (F : I → I → Prop)
    (hF : ∀ g : G, ∀ i j, F (g•i) (g•j) ↔ F i j) (H : Subgroup G) :
    H≤closure F hF H := fun _ hg i j _ => sameOrbit_of_mem H hg i j

theorem sameOrbit_closure_iff (F : I → I → Prop)
    (hF : ∀ g : G, ∀ i j, F (g•i) (g•j) ↔ F i j) (H : Subgroup G)
    {i j k l : I} (hij : F i j) :
    SameOrbit (closure F hF H) i j k l ↔ SameOrbit H i j k l := by
  constructor
  · rintro ⟨g,hg,h⟩
    have h' := hg i j hij
    rcases h with ⟨hi,hj⟩ | ⟨hi,hj⟩
    · rwa [hi,hj] at h'
    · rw [hi,hj] at h'
      exact sameOrbit_swap_target H h'
  · rintro ⟨g,hg,h⟩
    exact ⟨g,le_closure F hF H hg,h⟩

theorem closure_idempotent (F : I → I → Prop)
    (hF : ∀ g : G, ∀ i j, F (g•i) (g•j) ↔ F i j) (H : Subgroup G) :
    closure F hF (closure F hF H)=closure F hF H := by
  apply Subgroup.ext
  intro g
  constructor
  · intro hg i j hij
    exact (sameOrbit_closure_iff F hF H hij).mp (hg i j hij)
  · exact fun hg => le_closure F hF (closure F hF H) hg

theorem entry_eq_of_sameOrbit (M : I → I → K) (H : Subgroup G)
    (hM : ∀ i j, M i j=M j i)
    (hH : H≤FiniteGramStabilizer.stabilizer M) {i j k l : I}
    (h : SameOrbit H i j k l) : M k l=M i j := by
  obtain ⟨g,hg,h⟩ := h
  have he := hH hg i j
  rcases h with ⟨hi,hj⟩ | ⟨hi,hj⟩
  · rwa [hi,hj] at he
  · rw [hi,hj] at he
    exact (hM k l).trans he

theorem closure_le_stabilizer (em : ∀ P : Prop, P ∨ ¬P)
    (F : I → I → Prop)
    (hF : ∀ g : G, ∀ i j, F (g•i) (g•j) ↔ F i j)
    (M B : I → I → K) (H : Subgroup G)
    (hM : ∀ i j, M i j=M j i)
    (hB : ∀ g : G, FiniteGramStabilizer.Preserves B g)
    (hFixed : ∀ i j, ¬F i j → M i j=B i j)
    (hH : H≤FiniteGramStabilizer.stabilizer M) :
    closure F hF H≤FiniteGramStabilizer.stabilizer M := by
  intro g hg i j
  rcases em (F i j) with hij | hij
  · exact entry_eq_of_sameOrbit M H hM hH (hg i j hij)
  · have hgi : ¬F (g•i) (g•j) := fun h => hij ((hF g i j).mp h)
    rw [hFixed _ _ hgi,hFixed _ _ hij,hB]

theorem invariance_iff_closure (em : ∀ P : Prop, P ∨ ¬P)
    (F : I → I → Prop)
    (hF : ∀ g : G, ∀ i j, F (g•i) (g•j) ↔ F i j)
    (M B : I → I → K) (H : Subgroup G)
    (hM : ∀ i j, M i j=M j i)
    (hB : ∀ g : G, FiniteGramStabilizer.Preserves B g)
    (hFixed : ∀ i j, ¬F i j → M i j=B i j) :
    H≤FiniteGramStabilizer.stabilizer M ↔
      closure F hF H≤FiniteGramStabilizer.stabilizer M :=
  ⟨closure_le_stabilizer em F hF M B H hM hB hFixed,
   fun h g hg => h (le_closure F hF H hg)⟩

theorem stabilizer_closed (em : ∀ P : Prop, P ∨ ¬P)
    (F : I → I → Prop)
    (hF : ∀ g : G, ∀ i j, F (g•i) (g•j) ↔ F i j)
    (M B : I → I → K) (hM : ∀ i j, M i j=M j i)
    (hB : ∀ g : G, FiniteGramStabilizer.Preserves B g)
    (hFixed : ∀ i j, ¬F i j → M i j=B i j) :
    closure F hF (FiniteGramStabilizer.stabilizer M)=FiniteGramStabilizer.stabilizer M := by
  apply Subgroup.ext
  intro g
  exact ⟨fun hg => closure_le_stabilizer em F hF M B _ hM hB hFixed (fun _ h => h) hg,
    fun hg => le_closure F hF _ hg⟩

end PHI1Paper.FreePairOrbitClosure
