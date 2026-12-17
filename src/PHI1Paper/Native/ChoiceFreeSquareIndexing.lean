module

public import Mathlib.Data.List.Range
public import Mathlib.Data.List.Infix

@[expose] public section

/-! # Enumerating pairs by square prefixes -/

namespace PhiMeans.ChoiceFree.SquareIndexing

/-- The additions to the square with side length `n`: a column and then a row. -/
def shell (n : ℕ) : List (ℕ × ℕ) :=
  ((List.range n).map fun i => (i,n)) ++ ((List.range (n+1)).map fun j => (n,j))

/-- The pairs with both coordinates less than `n`, in enumeration order. -/
def indices : ℕ → List (ℕ × ℕ)
  | 0 => []
  | n+1 => indices n ++ shell n

@[simp] theorem length_indices (n : ℕ) : (indices n).length = n*n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [indices,shell,List.length_append,List.length_map,List.length_range,ih,
      Nat.add_mul,Nat.mul_add,Nat.one_mul,Nat.mul_one]
    omega

private theorem indices_prefix {m n : ℕ} (hmn : m ≤ n) : indices m <+: indices n := by
  induction hmn with
  | refl => exact ⟨[],List.append_nil _⟩
  | @step n _ ih =>
    exact ih.trans (List.prefix_append (indices n) (shell n))

private theorem mem_shell {n : ℕ} {p : ℕ × ℕ} :
    p ∈ shell n ↔ (p.1 < n ∧ p.2 = n) ∨ (p.1 = n ∧ p.2 ≤ n) := by
  constructor
  · intro hp
    rcases List.mem_append.mp hp with hc | hr
    · obtain ⟨i,hi,rfl⟩ := List.mem_map.mp hc
      exact Or.inl ⟨List.mem_range.mp hi,rfl⟩
    · obtain ⟨j,hj,rfl⟩ := List.mem_map.mp hr
      exact Or.inr ⟨rfl,Nat.le_of_lt_succ (List.mem_range.mp hj)⟩
  · rintro (⟨hi,hj⟩ | ⟨hi,hj⟩)
    · exact List.mem_append_left _ (List.mem_map.mpr ⟨p.1,List.mem_range.mpr hi,Prod.ext rfl hj.symm⟩)
    · exact List.mem_append_right _ (List.mem_map.mpr
        ⟨p.2,List.mem_range.mpr (Nat.lt_succ_of_le hj),Prod.ext hi.symm rfl⟩)

theorem mem_indices {n : ℕ} {p : ℕ × ℕ} :
    p ∈ indices n ↔ p.1 < n ∧ p.2 < n := by
  induction n with
  | zero => exact ⟨fun h => (List.not_mem_nil h).elim,fun h => (Nat.not_lt_zero _ h.1).elim⟩
  | succ n ih =>
    rw [indices,List.mem_append,ih,mem_shell]
    constructor
    · rintro (⟨hi,hj⟩ | ⟨hi,hj⟩ | ⟨hi,hj⟩)
      · exact ⟨hi.trans (Nat.lt_succ_self n),hj.trans (Nat.lt_succ_self n)⟩
      · exact ⟨hi.trans (Nat.lt_succ_self n),hj.symm ▸ Nat.lt_succ_self n⟩
      · exact ⟨hi.symm ▸ Nat.lt_succ_self n,Nat.lt_succ_of_le hj⟩
    · rintro ⟨hi,hj⟩
      rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hi) with hi | hi
      · rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hj) with hj | hj
        · exact Or.inl ⟨hi,hj⟩
        · exact Or.inr (Or.inl ⟨hi,hj⟩)
      · exact Or.inr (Or.inr ⟨hi,Nat.le_of_lt_succ hj⟩)

private theorem range_pairwise_ne (n : ℕ) : (List.range n).Pairwise (· ≠ ·) := by
  induction n with
  | zero => exact List.Pairwise.nil
  | succ n ih =>
    rw [List.range_succ,List.pairwise_append]
    refine ⟨ih,List.pairwise_singleton _ _,?_⟩
    intro i hi j hj
    exact (List.mem_singleton.mp hj).symm ▸ (Nat.ne_of_lt (List.mem_range.mp hi))

private theorem shell_pairwise (n : ℕ) : (shell n).Pairwise (· ≠ ·) := by
  rw [shell,List.pairwise_append]
  refine ⟨List.pairwise_map.mpr ((range_pairwise_ne n).imp ?_),
    List.pairwise_map.mpr ((range_pairwise_ne (n+1)).imp ?_),?_⟩
  · exact fun h hEq => h (congrArg Prod.fst hEq)
  · exact fun h hEq => h (congrArg Prod.snd hEq)
  · intro a ha b hb
    obtain ⟨i,hi,rfl⟩ := List.mem_map.mp ha
    obtain ⟨j,_,rfl⟩ := List.mem_map.mp hb
    exact fun hEq => (Nat.ne_of_lt (List.mem_range.mp hi)) (congrArg Prod.fst hEq)

private theorem indices_pairwise (n : ℕ) : (indices n).Pairwise (· ≠ ·) := by
  induction n with
  | zero => exact List.Pairwise.nil
  | succ n ih =>
    rw [indices,List.pairwise_append]
    refine ⟨ih,shell_pairwise n,?_⟩
    intro a ha b hb h
    subst b
    have H := mem_indices.mp ha
    rcases mem_shell.mp hb with ⟨_,h₂⟩ | ⟨h₁,_⟩
    · exact (Nat.ne_of_lt H.2) h₂
    · exact (Nat.ne_of_lt H.1) h₁

/-- Read the pair at a given index from any square large enough to
contain it. The square of side `k+1` always suffices for index `k`. -/
def pairAt (k : ℕ) : ℕ × ℕ :=
  (indices (k+1))[k]'(by
    rw [length_indices]
    exact (Nat.lt_succ_self k).trans_le (Nat.le_mul_self (k+1)))

private theorem pairAt_eq_getElem {k n : ℕ} (hk : k < (indices n).length) :
    pairAt k = (indices n)[k] := by
  let m := max (k+1) n
  have h₁ : indices (k+1) <+: indices m := indices_prefix (le_max_left _ _)
  have h₂ : indices n <+: indices m := indices_prefix (le_max_right _ _)
  have hK : k < (indices (k+1)).length := by
    rw [length_indices]
    exact (Nat.lt_succ_self k).trans_le (Nat.le_mul_self (k+1))
  exact (h₁.getElem hK).trans (h₂.getElem hk).symm

/-- The prefix with `n*n` terms enumerates exactly the square of side
length `n`, in the recorded order. -/
theorem prefix_pairs (n : ℕ) : (List.range (n*n)).map pairAt = indices n := by
  apply List.ext_getElem
  · rw [List.length_map,List.length_range,length_indices]
  · intro k hk hk'
    rw [List.getElem_map,List.getElem_range]
    exact pairAt_eq_getElem hk'

theorem pairAt_injective : Function.Injective pairAt := by
  intro i j h
  let n := max (i+1) (j+1)
  have hi : i < (indices n).length := by
    rw [length_indices]
    exact ((Nat.lt_succ_self i).trans_le (le_max_left _ _)).trans_le (Nat.le_mul_self n)
  have hj : j < (indices n).length := by
    rw [length_indices]
    exact ((Nat.lt_succ_self j).trans_le (le_max_right _ _)).trans_le (Nat.le_mul_self n)
  have he : (indices n)[i] = (indices n)[j] :=
    (pairAt_eq_getElem hi).symm.trans (h.trans (pairAt_eq_getElem hj))
  rcases Nat.lt_trichotomy i j with hij | hij | hij
  · exact ((List.pairwise_iff_getElem.mp (indices_pairwise n) i j hi hj hij) he).elim
  · exact hij
  · exact ((List.pairwise_iff_getElem.mp (indices_pairwise n) j i hj hi hij) he.symm).elim

theorem pairAt_surjective : Function.Surjective pairAt := by
  intro p
  let n := max p.1 p.2+1
  have h : p ∈ indices n := mem_indices.mpr
    ⟨Nat.lt_succ_of_le (le_max_left _ _),Nat.lt_succ_of_le (le_max_right _ _)⟩
  obtain ⟨k,hk,hp⟩ := List.mem_iff_getElem.mp h
  exact ⟨k,(pairAt_eq_getElem hk).trans hp⟩

end PhiMeans.ChoiceFree.SquareIndexing
