module

public import PHI1Paper.FiniteEvenPermutations
public import PHI1Paper.TreeGramStabilizers

@[expose] public section

/-! # Alternating symmetry forces full leaf symmetry

Five fixed leaves suffice for the four-colour pigeonhole argument.  The
remaining three- and four-leaf certificates are reduced in the kernel on
recursive Boolean masks.  Parity is corrected by explicit transposition
words, so neither a permutation-sign oracle nor representatives are chosen.
-/

namespace PHI1Paper.TreeAlternatingOrbits

open PhiMeans.ChoiceFree PHI1ACFree
open MaskAlgebra MaskPermutations ProperTreeCoordinates ProperTreeSymmetry
open PHI1Choice.FiniteGram PSDGram GeneralTreeGram
open FinitePartialPermutation FiniteEvenPermutations

local instance (priority := 3000) leafGroup (n : ℕ) : Group (Equiv.Perm (Fin n)) :=
  TreeEquivariantExistence.leafPermutationGroup n

private instance maskDecision (n : ℕ) : DecidableEq (Mask n) := maskDecidableEq n

private instance boolForallDecision (P : Bool → Prop) [DecidablePred P] :
    Decidable (∀ b, P b) :=
  decidable_of_iff (P false ∧ P true)
    ⟨fun h b => by cases b; exact h.1; exact h.2,fun h => ⟨h false,h true⟩⟩

private instance unitForallDecision (P : PUnit → Prop) [DecidablePred P] :
    Decidable (∀ x, P x) :=
  decidable_of_iff (P PUnit.unit)
    ⟨fun h x => by cases x; exact h,fun h => h PUnit.unit⟩

private instance pairForallDecision {α β : Type*} (P : α × β → Prop)
    [Decidable (∀ a b, P (a,b))] : Decidable (∀ x, P x) :=
  decidable_of_iff (∀ a b, P (a,b))
    ⟨fun h x => h x.1 x.2,fun h a b => h (a,b)⟩

private instance finExistsDecision : (n : ℕ) → (P : Fin n → Prop) →
    [DecidablePred P] → Decidable (∃ i, P i)
  | 0, _, _ => isFalse (fun ⟨i,_⟩ => Fin.elim0 i)
  | n+1, P, _ =>
    letI := finExistsDecision n (fun i => P i.succ)
    decidable_of_iff (P 0 ∨ ∃ i : Fin n, P i.succ)
      ⟨fun h => h.elim (fun h => ⟨0,h⟩) (fun ⟨i,h⟩ => ⟨i.succ,h⟩),
       fun ⟨i,h⟩ => Fin.cases (fun h => Or.inl h)
         (fun j h => Or.inr ⟨j,h⟩) i h⟩

private instance maskForallDecision : (n : ℕ) → (P : Mask n → Prop) →
    [DecidablePred P] → Decidable (∀ A, P A)
  | 0, P, _ => decidable_of_iff (P PUnit.unit)
      ⟨fun h A => by cases A; exact h,fun h => h PUnit.unit⟩
  | n+1, P, _ =>
    letI := maskForallDecision n (fun A => P (false,A))
    letI := maskForallDecision n (fun A => P (true,A))
    decidable_of_iff ((∀ A, P (false,A)) ∧ ∀ A, P (true,A))
      ⟨fun h A => by rcases A with ⟨b,A⟩; cases b; exact h.1 A; exact h.2 A,
       fun h => ⟨fun A => h (false,A),fun A => h (true,A)⟩⟩

theorem relabel_swap_fixed {n : ℕ} (A : Mask n) (a b : Fin n)
    (hab : bit A a=bit A b) : relabel (swap a b) A=A := by
  apply ext_bits
  intro i
  rw [bit_relabel]
  change bit A (swap a b i)=bit A i
  by_cases hi : i=a
  · subst i
    rw [swap_left]
    exact hab.symm
  · by_cases hj : i=b
    · subst i
      rw [swap_right]
      exact hab
    · rw [swap_fixed hi hj]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 2000000 in
theorem five_four_colours : ∀ a b c d e : Bool × Bool,
    a=b ∨ a=c ∨ a=d ∨ a=e ∨ b=c ∨ b=d ∨ b=e ∨ c=d ∨ c=e ∨ d=e := by
  decide

theorem five_leaves_same_colour {n : ℕ} (hn : 5≤n) (f : Fin n → Bool × Bool) :
    ∃ a b : Fin n, a≠b ∧ f a=f b := by
  let i0 : Fin n := ⟨0,by omega⟩
  let i1 : Fin n := ⟨1,by omega⟩
  let i2 : Fin n := ⟨2,by omega⟩
  let i3 : Fin n := ⟨3,by omega⟩
  let i4 : Fin n := ⟨4,by omega⟩
  have h := five_four_colours (f i0) (f i1) (f i2) (f i3) (f i4)
  rcases h with h | h | h | h | h | h | h | h | h | h
  · exact ⟨i0,i1,by intro he; have := congrArg Fin.val he; dsimp [i0,i1] at this; omega,h⟩
  · exact ⟨i0,i2,by intro he; have := congrArg Fin.val he; dsimp [i0,i2] at this; omega,h⟩
  · exact ⟨i0,i3,by intro he; have := congrArg Fin.val he; dsimp [i0,i3] at this; omega,h⟩
  · exact ⟨i0,i4,by intro he; have := congrArg Fin.val he; dsimp [i0,i4] at this; omega,h⟩
  · exact ⟨i1,i2,by intro he; have := congrArg Fin.val he; dsimp [i1,i2] at this; omega,h⟩
  · exact ⟨i1,i3,by intro he; have := congrArg Fin.val he; dsimp [i1,i3] at this; omega,h⟩
  · exact ⟨i1,i4,by intro he; have := congrArg Fin.val he; dsimp [i1,i4] at this; omega,h⟩
  · exact ⟨i2,i3,by intro he; have := congrArg Fin.val he; dsimp [i2,i3] at this; omega,h⟩
  · exact ⟨i2,i4,by intro he; have := congrArg Fin.val he; dsimp [i2,i4] at this; omega,h⟩
  · exact ⟨i3,i4,by intro he; have := congrArg Fin.val he; dsimp [i3,i4] at this; omega,h⟩

def UnorderedPairSwap {n : ℕ} (A B : Mask n) : Prop :=
  ∃ a b : Fin n, a≠b ∧
    ((relabel (swap a b) A=A ∧ relabel (swap a b) B=B) ∨
     (relabel (swap a b) A=B ∧ relabel (swap a b) B=A))

theorem unordered_pair_swap_large {n : ℕ} (hn : 5≤n) (A B : Mask n) :
    UnorderedPairSwap A B := by
  obtain ⟨a,b,hab,hc⟩ := five_leaves_same_colour hn (fun i => (bit A i,bit B i))
  exact ⟨a,b,hab,Or.inl ⟨relabel_swap_fixed A a b (congrArg Prod.fst hc),
    relabel_swap_fixed B a b (congrArg Prod.snd hc)⟩⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 2000000 in
theorem unordered_pair_swap_four : ∀ A B : Mask 4, UnorderedPairSwap A B := by
  unfold UnorderedPairSwap
  decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 2000000 in
theorem unordered_pair_swap_three :
    ∀ A B : Mask 3, Proper A → Proper B → UnorderedPairSwap A B := by
  unfold UnorderedPairSwap
  decide

theorem unordered_pair_swap {n : ℕ} (hn : 3≤n)
    (A B : Mask n) (hA : Proper A) (hB : Proper B) : UnorderedPairSwap A B := by
  by_cases hlarge : 5≤n
  · exact unordered_pair_swap_large hlarge A B
  · have hnsmall : n=3 ∨ n=4 := by omega
    rcases hnsmall with rfl | rfl
    · exact unordered_pair_swap_three A B hA hB
    · exact unordered_pair_swap_four A B

theorem exists_even_same_unordered_images {n : ℕ} (hn : 3≤n)
    (σ : Equiv.Perm (Fin n)) (A B : Mask n) (hA : Proper A) (hB : Proper B) :
    ∃ τ : Equiv.Perm (Fin n), Even τ ∧
      ((relabel τ A=relabel σ A ∧ relabel τ B=relabel σ B) ∨
       (relabel τ A=relabel σ B ∧ relabel τ B=relabel σ A)) := by
  obtain ⟨a,b,hab,hfix⟩ := unordered_pair_swap hn A B hA hB
  rcases even_or_right_swap_even σ a b hab with he | he
  · exact ⟨σ,he,Or.inl ⟨rfl,rfl⟩⟩
  · refine ⟨(swap a b).trans σ,he,?_⟩
    rcases hfix with ⟨ha,hb⟩ | ⟨ha,hb⟩
    · exact Or.inl ⟨by rw [relabel_composition,ha],by rw [relabel_composition,hb]⟩
    · exact Or.inr ⟨by rw [relabel_composition,ha],by rw [relabel_composition,hb]⟩

/-- This concerns the actual proper-cluster Gram indices for every n≥3. -/
theorem full_invariance_of_alternating {n : ℕ} (hn : 3≤n) (M : ProperMatrix n)
    (hM : Symmetric M)
    (hEven : ∀ τ : Equiv.Perm (Fin n), Even τ →
      PSDPermutations.Invariant M (indexPermutation τ)) :
    ∀ σ : Equiv.Perm (Fin n), PSDPermutations.Invariant M (indexPermutation σ) := by
  intro σ i j
  obtain ⟨τ,hτ,himages⟩ := exists_even_same_unordered_images hn σ
    (cluster i) (cluster j) (cluster_proper i) (cluster_proper j)
  have he := hEven τ hτ i j
  rcases himages with ⟨hi,hj⟩ | ⟨hi,hj⟩
  · have hi' : indexPermutation τ i=indexPermutation σ i := by
      apply cluster_injective
      rwa [cluster_indexPermutation,cluster_indexPermutation]
    have hj' : indexPermutation τ j=indexPermutation σ j := by
      apply cluster_injective
      rwa [cluster_indexPermutation,cluster_indexPermutation]
    rwa [hi',hj'] at he
  · have hi' : indexPermutation τ i=indexPermutation σ j := by
      apply cluster_injective
      rwa [cluster_indexPermutation,cluster_indexPermutation]
    have hj' : indexPermutation τ j=indexPermutation σ i := by
      apply cluster_injective
      rwa [cluster_indexPermutation,cluster_indexPermutation]
    rw [hi',hj'] at he
    exact (hM _ _).trans he

theorem alternating_invariance_iff_full {n : ℕ} (hn : 3≤n)
    (M : ProperMatrix n) (hM : Symmetric M) :
    (∀ τ : Equiv.Perm (Fin n), τ∈alternating n →
      PSDPermutations.Invariant M (indexPermutation τ)) ↔
    (∀ σ : Equiv.Perm (Fin n), PSDPermutations.Invariant M (indexPermutation σ)) :=
  ⟨full_invariance_of_alternating hn M hM,fun h τ _ => h τ⟩

theorem stabilizer_full_of_alternating {n : ℕ} (hn : 3≤n)
    (M : ProperMatrix n) (hM : Symmetric M)
    (hEven : alternating n≤TreeGramStabilizers.stabilizer M) :
    TreeGramStabilizers.stabilizer M=FiniteGramStabilizer.fullSubgroup := by
  apply Subgroup.ext
  intro σ
  constructor
  · intro _
    exact True.intro
  · intro _
    exact full_invariance_of_alternating hn M hM hEven σ

end PHI1Paper.TreeAlternatingOrbits
