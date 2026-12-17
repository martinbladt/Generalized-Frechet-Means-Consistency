module

public import PHI1ACFree.MaskCounting
public import PHI1Equivariance.PermutationAction

@[expose] public section

/-! # Explicit leaf permutations of recursive Boolean masks

Every reindexing below uses the concrete finite carrier. No conversion from
finiteness to an enumeration and no selected inverse is used. -/

namespace PHI1ACFree.MaskPermutations
open MaskAlgebra
open scoped BigOperators

instance maskDecidableEq : (n : ℕ) → DecidableEq (Mask n)
  | 0 => inferInstanceAs (DecidableEq PUnit)
  | n+1 =>
    letI := maskDecidableEq n
    inferInstanceAs (DecidableEq (Bool × Mask n))

theorem ext_bits {n : ℕ} {A B : Mask n} (h : ∀ i, bit A i = bit B i) : A = B := by
  rw [← fromBits_bit A, ← fromBits_bit B]
  exact congrArg fromBits (funext h)

def relabel {n : ℕ} (σ : Equiv.Perm (Fin n)) (A : Mask n) : Mask n :=
  fromBits (fun i => bit A (σ.symm i))

theorem bit_relabel {n : ℕ} (σ : Equiv.Perm (Fin n)) (A : Mask n) (i : Fin n) :
    bit (relabel σ A) i = bit A (σ.symm i) := bit_fromBits _ _

theorem bit_relabel_apply {n : ℕ} (σ : Equiv.Perm (Fin n)) (A : Mask n) (i : Fin n) :
    bit (relabel σ A) (σ i) = bit A i := by
  rw [bit_relabel, σ.symm_apply_apply]

theorem relabel_inverse {n : ℕ} (σ : Equiv.Perm (Fin n)) (A : Mask n) :
    relabel σ.symm (relabel σ A) = A := by
  apply ext_bits
  intro i
  rw [bit_relabel, bit_relabel]
  exact congrArg (bit A) (σ.symm_apply_apply i)

theorem relabel_identity {n : ℕ} (A : Mask n) : relabel (Equiv.refl _) A = A := by
  apply ext_bits
  intro i
  exact bit_relabel _ _ _

theorem relabel_composition {n : ℕ} (σ τ : Equiv.Perm (Fin n)) (A : Mask n) :
    relabel (τ.trans σ) A = relabel σ (relabel τ A) := by
  apply ext_bits
  intro i
  simp only [bit_relabel]
  rfl

def equivalence {n : ℕ} (σ : Equiv.Perm (Fin n)) : Mask n ≃ Mask n where
  toFun := relabel σ
  invFun := relabel σ.symm
  left_inv := relabel_inverse σ
  right_inv := relabel_inverse σ.symm

section Sums
variable {K : Type*} [CommRing K]

theorem finSum_eq_indices {n : ℕ} (f : Fin n → K) :
    finSum f = ∑ i ∈ PHI1Equivariance.PermutationAction.indices n, f i := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [PHI1Equivariance.PermutationAction.fin_sum_succ]
    change f 0 + finSum (fun i => f i.succ) = _
    rw [ih]

theorem finSum_reindex {n : ℕ} (σ : Equiv.Perm (Fin n)) (f : Fin n → K) :
    finSum (fun i => f (σ i)) = finSum f := by
  rw [finSum_eq_indices, finSum_eq_indices]
  exact PHI1Equivariance.PermutationAction.sum_reindex σ f

theorem pair_eq {n : ℕ} (a b : Bool) (A B : Mask n) :
    ((a,A) : Mask (n+1)) = (b,B) ↔ a=b ∧ A=B := by
  constructor
  · intro h
    exact ⟨congrArg Prod.fst h, congrArg Prod.snd h⟩
  · rintro ⟨rfl, rfl⟩
    rfl

theorem sum_single {n : ℕ} (A : Mask n) (c : K) :
    sum (fun B => if B = A then c else 0) = c := by
  induction n with
  | zero => cases A; rfl
  | succ n ih =>
    rcases A with ⟨b, A⟩
    change (sum (fun B : Mask n => if ((false,B) : Bool × Mask n) = (b,A) then c else 0)) +
      sum (fun B : Mask n => if ((true,B) : Bool × Mask n) = (b,A) then c else 0) = c
    cases b <;> simp only [Prod.mk.injEq, Bool.false_eq_true,
      Bool.true_eq_false, false_and, true_and, ↓reduceIte, sum_zero, zero_add, add_zero, ih]

theorem sum_equiv {n : ℕ} (e : Mask n ≃ Mask n) (f : Mask n → K) :
    sum (fun A => f (e A)) = sum f := by
  calc
    _ = sum (fun B => sum (fun A => if A = e B then f (e B) else 0)) := by
      apply congrArg sum
      funext B
      exact (sum_single (e B) (f (e B))).symm
    _ = sum (fun A => sum (fun B => if A = e B then f (e B) else 0)) := sum_swap _
    _ = sum (fun A => sum (fun B => if B = e.symm A then f A else 0)) := by
      apply congrArg sum
      funext A
      apply congrArg sum
      funext B
      by_cases h : B = e.symm A
      · subst B
        rw [e.apply_symm_apply, if_pos rfl, if_pos rfl]
      · have hh : A ≠ e B := by
          intro he
          apply h
          rw [he, e.symm_apply_apply]
        rw [if_neg h, if_neg hh]
    _ = sum f := by
      apply congrArg sum
      funext A
      exact sum_single (e.symm A) (f A)

theorem sum_relabel {n : ℕ} (σ : Equiv.Perm (Fin n)) (f : Mask n → K) :
    sum (fun A => f (relabel σ A)) = sum f := sum_equiv (equivalence σ) f

end Sums

theorem card_relabel {n : ℕ} (σ : Equiv.Perm (Fin n)) (A : Mask n) :
    card (relabel σ A) = card A := by
  apply Int.ofNat.inj
  calc
    (card (relabel σ A) : ℤ) = finSum (fun i => if bit (relabel σ A) i = true then 1 else 0) :=
      (finSum_bit _).symm
    _ = finSum (fun i => if bit A (σ.symm i) = true then (1 : ℤ) else 0) := by
      apply congrArg finSum
      funext i
      rw [bit_relabel]
    _ = finSum (fun i => if bit A i = true then (1 : ℤ) else 0) := finSum_reindex σ.symm (fun i => if bit A i = true then (1 : ℤ) else 0)
    _ = (card A : ℤ) := finSum_bit A

theorem proper_relabel_iff {n : ℕ} (σ : Equiv.Perm (Fin n)) (A : Mask n) :
    Proper (relabel σ A) ↔ Proper A := by
  unfold Proper
  rw [card_relabel]

theorem below_relabel_iff {n : ℕ} (σ : Equiv.Perm (Fin n)) (A B : Mask n) :
    Below (relabel σ A) (relabel σ B) ↔ Below A B := by
  constructor
  · intro h
    apply (below_iff_bits _ _).mpr
    intro i hi
    have hh := (below_iff_bits _ _).mp h (σ i)
    rw [bit_relabel_apply, bit_relabel_apply] at hh
    exact hh hi
  · intro h
    apply (below_iff_bits _ _).mpr
    intro i hi
    rw [bit_relabel] at hi ⊢
    exact (below_iff_bits _ _).mp h _ hi

end PHI1ACFree.MaskPermutations
