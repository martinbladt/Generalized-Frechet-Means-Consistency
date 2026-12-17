module

public import PHI1Equivariance.GramQuotient
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Data.Fin.Embedding

@[expose] public section

/-! # Permutation symmetries of a finite Gram family, without choice

The finite enumeration is constructed directly: the standard `Fin.fintype`
instance depends transitively on choice through `List.nodup_finRange` in this
Mathlib version. Reindexing uses the choice-free `Finset.sum_equiv` rather than
its `Fintype` wrappers.
-/

namespace PHI1Equivariance.PermutationAction

open PHI1Choice.FiniteGram
open PHI1Equivariance.GramQuotient
open scoped BigOperators

theorem succ_not_mem {n : ℕ} (s : Finset (Fin n)) :
    (0 : Fin (n+1)) ∉ s.map (Fin.succEmb n) := by
  intro h
  obtain ⟨j, _, hj⟩ := Finset.mem_map.mp h
  exact Fin.succ_ne_zero j hj

/-- A direct enumeration with its no-duplication certificate built by recursion. -/
def indices : (n : ℕ) → Finset (Fin n)
  | 0 => ∅
  | n+1 => Finset.cons 0 ((indices n).map (Fin.succEmb n)) (succ_not_mem (indices n))

theorem mem_indices {n : ℕ} (i : Fin n) : i ∈ indices n := by
  induction n with
  | zero => exact Fin.elim0 i
  | succ n ih =>
    refine Fin.cases ?_ (fun j => ?_) i
    · exact Finset.mem_cons.mpr (Or.inl rfl)
    · exact Finset.mem_cons.mpr (Or.inr (Finset.mem_map.mpr ⟨j, ih j, rfl⟩))

theorem fin_sum_succ {M : Type*} [AddCommMonoid M] {n : ℕ}
    (f : Fin (n+1) → M) :
    (∑ i ∈ indices (n+1), f i) = f 0 + ∑ i ∈ indices n, f i.succ := by
  change (∑ i ∈ Finset.cons 0 ((indices n).map (Fin.succEmb n))
    (succ_not_mem (indices n)), f i) = _
  rw [Finset.sum_cons, Finset.sum_map]
  rfl

theorem sum_reindex {M : Type*} [AddCommMonoid M] {r : ℕ}
    (σ : Equiv.Perm (Fin r)) (f : Fin r → M) :
    (∑ i ∈ indices r, f (σ i)) = ∑ i ∈ indices r, f i := by
  exact Finset.sum_equiv σ
    (fun _ => ⟨fun _ => mem_indices _, fun _ => mem_indices _⟩)
    (fun _ _ => rfl)

variable {K : Type*} [CommRing K]
variable {r d : ℕ}

theorem combine_eq_sum (v : Fin r → Fin d → K) (a : Fin r → K) (k : Fin d) :
    combine v a k = ∑ i ∈ indices r, a i * v i k := by
  induction r with
  | zero => rfl
  | succ r ih =>
    rw [fin_sum_succ]
    change a 0 * v 0 k + combine (fun i : Fin r => v i.succ)
      (fun i : Fin r => a i.succ) k = _
    rw [ih]

/-- The contravariant reindexing convention gives a left action. -/
def permute (σ : Equiv.Perm (Fin r)) (a : Fin r → K) : Fin r → K :=
  fun i => a (σ.symm i)

theorem combine_permute (v : Fin r → Fin d → K)
    (σ : Equiv.Perm (Fin r)) (a : Fin r → K) :
    combine v (permute σ a) = combine (fun i => v (σ i)) a := by
  funext k
  rw [combine_eq_sum, combine_eq_sum]
  apply Finset.sum_equiv σ.symm
  · intro i
    exact ⟨fun _ => mem_indices _, fun _ => mem_indices _⟩
  · intro i _
    simp only [permute, Equiv.apply_symm_apply]

theorem permute_preserves_gram (v : Fin r → Fin d → K)
    (σ : Equiv.Perm (Fin r))
    (h : ∀ i j, gram v (σ i) (σ j) = gram v i j) :
    PreservesGramForm v (permute σ) := by
  intro a b
  rw [combine_permute, combine_permute]
  exact gram_preserves_combinations (fun i => v (σ i)) v h a b

end PHI1Equivariance.PermutationAction
