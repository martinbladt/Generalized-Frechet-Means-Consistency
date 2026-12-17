module
public import PHI1Paper.SmallLeafProbe

@[expose] public section
namespace PHI1Paper.SupportedClosure
open PhiMeans.ChoiceFree PHI1ACFree MaskAlgebra MaskPermutations ClusterHeights
open ProperTreeCoordinates ProperTreeSymmetry TreePairOrbits TreeFreePairClosure
open TreeAlternatingOrbits FinitePartialPermutation FiniteEvenPermutations
open TreeExactGroupRealization TreeEquivariantExistence BranchRestriction
set_option autoImplicit false
attribute [local instance 3000] leafGroup
variable {n k : ℕ}

theorem coset_contains_even (H : Subgroup (Perm n)) (σ : Perm n)
    (h : ∀ a b : Fin n, a≠b → (swap a b).trans σ ∈ H) : alternating n ≤ H := by
  have words (L : Word n) (hl : Valid L) :
      (L.length%2=0 → evaluate L ∈ H) ∧
      (L.length%2=1 → (evaluate L).trans σ ∈ H) := by
    induction L with
    | nil =>
      refine ⟨fun _ => H.one_mem,?_⟩
      intro he; simp at he
    | cons p l ih =>
      have hp := h p.1 p.2 (hl p List.mem_cons_self)
      have hu := ih (fun x hx => hl x (List.mem_cons_of_mem _ hx))
      rw [List.length_cons,evaluate]
      constructor
      · intro he
        have ht := H.mul_mem (H.inv_mem hp) (hu.2 (by omega))
        have eq : ((evaluate l).trans σ).trans ((swap p.1 p.2).trans σ).symm =
            (evaluate l).trans (swap p.1 p.2) := by
          apply Equiv.ext; intro x
          exact congrArg (swap p.1 p.2) (σ.symm_apply_apply (evaluate l x))
        exact eq ▸ (show ((evaluate l).trans σ).trans ((swap p.1 p.2).trans σ).symm ∈ H from ht)
      · intro he
        have ht := H.mul_mem hp (hu.1 (by omega))
        exact ht
  rintro τ ⟨L,hv,he,rfl⟩
  exact (words L hv).1 he

theorem exception (lo : 3 ≤ n) (hi : n ≤ 5) (H : Subgroup (Perm n)) (σ : Perm n)
    (hc : σ ∈ orbitClosure H) (hn : σ ∉ H) : H = alternating n := by
  have h := probe_coset lo hi H σ hc hn
  have sub := coset_contains_even H σ h
  apply le_antisymm _ sub
  intro π hp
  let a : Fin n := ⟨0,by omega⟩
  let b : Fin n := ⟨1,by omega⟩
  have hab : a≠b := fun e => Nat.zero_ne_one (congrArg Fin.val e)
  rcases even_or_right_swap_even π a b hab with he|he
  · exact he
  · have ht := H.mul_mem (H.inv_mem hp) (sub he)
    have hs : swap a b ∈ H := by
      have e : ((swap a b).trans π).trans π.symm = swap a b :=
        Equiv.ext (fun i => π.symm_apply_apply _)
      exact e ▸ (show ((swap a b).trans π).trans π.symm ∈ H from ht)
    have hσ := H.mul_mem (h a b hab) (H.inv_mem hs)
    have e : (swap a b).symm.trans ((swap a b).trans σ) = σ :=
      Equiv.ext (fun i => congrArg σ ((swap a b).apply_symm_apply i))
    exact (hn (e ▸ (show (swap a b).symm.trans ((swap a b).trans σ) ∈ H from hσ))).elim

/-- Exhaustive exact-group classification. This includes every subgroup
without having to enumerate subgroups or quotient by conjugacy. -/
theorem closed_iff_ne_alternating (em : ∀ P : Prop, P ∨ ¬ P)
    (lo : 3 ≤ n) (hi : n ≤ 5) (H : Subgroup (Perm n)) :
    orbitClosure H = H ↔ H ≠ alternating n := by
  constructor
  · rintro h rfl
    obtain ⟨q,hq⟩ := (projective_exact_group_iff_closed em (by omega) _).mpr h
    exact (alternating_never_exact em lo q).1 hq
  · intro h
    apply le_antisymm _ (le_orbitClosure H)
    intro σ hσ
    rcases em (σ ∈ H) with hs|hs
    · exact hs
    · exact (h (exception lo hi H σ hσ hs)).elim

theorem exact_small_groups (em : ∀ P : Prop, P ∨ ¬ P) (lo : 3 ≤ n) (hi : n ≤ 5)
    (H : Subgroup (Perm n)) :
    ((∃ q, ExactProjectiveRealization em (by omega : 2≤n) H q) ↔ H ≠ alternating n) ∧
    ((∃ q, ExactConeRealization em (by omega : 2≤n) H q) ↔ H ≠ alternating n) := by
  rw [projective_exact_group_iff_closed,cone_exact_group_iff_closed,closed_iff_ne_alternating em lo hi]
  exact ⟨Iff.rfl,Iff.rfl⟩

end PHI1Paper.SupportedClosure
