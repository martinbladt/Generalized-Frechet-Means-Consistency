module

public import PHI1ACFree.MaskIndex

@[expose] public section

/-! # Explicit finite indexing of precisely the proper clusters

Boolean predicates are enumerated by recursion on the leaf number.  The
construction neither invokes Fintype.ofFinite nor selects representatives.
-/

namespace PHI1ACFree.ProperClusterIndex
open MaskAlgebra

def sumNat : {n : ℕ} → (Mask n → ℕ) → ℕ
  | 0, f => f PUnit.unit
  | n+1, f => sumNat (fun A : Mask n => f (false, A)) +
      sumNat (fun A : Mask n => f (true, A))

def count {n : ℕ} (p : Mask n → Bool) : ℕ :=
  sumNat (fun A => if p A then 1 else 0)

def Selected {n : ℕ} (p : Mask n → Bool) := {A : Mask n // p A = true}

def encode : {n : ℕ} → (p : Mask n → Bool) → Selected p → Fin (count p)
  | 0, p, A => ⟨0, by
      have h : p PUnit.unit = true := by
        rcases A with ⟨A,hA⟩
        cases A
        exact hA
      change 0 < (if p PUnit.unit then 1 else 0)
      rw [h]
      decide⟩
  | n+1, p, ⟨(false, A), h⟩ =>
      (encode (fun B : Mask n => p (false, B)) ⟨A,h⟩).castAdd
        (count (fun B : Mask n => p (true, B)))
  | n+1, p, ⟨(true, A), h⟩ =>
      (encode (fun B : Mask n => p (true, B)) ⟨A,h⟩).natAdd
        (count (fun B : Mask n => p (false, B)))

def decode : {n : ℕ} → (p : Mask n → Bool) → Fin (count p) → Selected p
  | 0, p, i => ⟨PUnit.unit, by
      have hi := i.isLt
      change i.val < (if p PUnit.unit then 1 else 0) at hi
      cases h : p PUnit.unit with
      | false => simp only [h, Bool.false_eq_true, ↓reduceIte, Nat.not_lt_zero] at hi
      | true => rfl⟩
  | n+1, p, i => Fin.addCases
      (fun j => ⟨(false, (decode (fun B : Mask n => p (false, B)) j).val),
        (decode (fun B : Mask n => p (false, B)) j).property⟩)
      (fun j => ⟨(true, (decode (fun B : Mask n => p (true, B)) j).val),
        (decode (fun B : Mask n => p (true, B)) j).property⟩) i

theorem decode_encode {n : ℕ} (p : Mask n → Bool) (A : Selected p) :
    decode p (encode p A) = A := by
  induction n with
  | zero => apply Subtype.ext; cases A.val; rfl
  | succ n ih =>
    rcases A with ⟨⟨b,A⟩,h⟩
    cases b
    · apply Subtype.ext
      simp only [encode, decode]
      erw [Fin.addCases_left]
      exact congrArg (fun B : Selected (fun C : Mask n => p (false,C)) => (false,B.val))
        (ih _ ⟨A,h⟩)
    · apply Subtype.ext
      simp only [encode, decode]
      erw [Fin.addCases_right]
      exact congrArg (fun B : Selected (fun C : Mask n => p (true,C)) => (true,B.val))
        (ih _ ⟨A,h⟩)

theorem encode_decode {n : ℕ} (p : Mask n → Bool) (i : Fin (count p)) :
    encode p (decode p i) = i := by
  induction n with
  | zero =>
    apply Fin.ext
    have hp := (decode p i).property
    change p PUnit.unit = true at hp
    have hi := i.isLt
    change i.val < (if p PUnit.unit then 1 else 0) at hi
    rw [hp] at hi
    change 0 = i.val
    simp only [↓reduceIte] at hi
    omega
  | succ n ih =>
    refine Fin.addCases (fun j => ?_) (fun j => ?_) i
    · simp only [decode, Fin.addCases_left, encode]
      exact congrArg (Fin.castAdd (count (fun B : Mask n => p (true,B)))) (ih _ j)
    · simp only [decode, Fin.addCases_right, encode]
      exact congrArg (Fin.natAdd (count (fun B : Mask n => p (false,B)))) (ih _ j)

def equivalence {n : ℕ} (p : Mask n → Bool) : Fin (count p) ≃ Selected p where
  toFun := decode p
  invFun := encode p
  left_inv := encode_decode p
  right_inv := decode_encode p

theorem sumNat_zero (n : ℕ) : sumNat (fun _ : Mask n => 0) = 0 := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [sumNat, ih, Nat.add_zero]

theorem sumNat_add {n : ℕ} (f g : Mask n → ℕ) :
    sumNat (fun A => f A+g A) = sumNat f+sumNat g := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [sumNat, ih]
    omega

theorem sumNat_one (n : ℕ) : sumNat (fun _ : Mask n => 1) = 2^n := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [sumNat, ih, Nat.pow_succ]; omega

theorem sumNat_card_zero (n : ℕ) :
    sumNat (fun A : Mask n => if card A=0 then 1 else 0) = 1 := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [sumNat, card, Bool.false_eq_true, ↓reduceIte, Nat.zero_add]
    have he : (fun A : Mask n => if 1+card A=0 then 1 else 0) = (fun _ => 0) := by
      funext A
      rw [if_neg (by omega)]
    rw [he, sumNat_zero, ih, Nat.add_zero]

theorem sumNat_card_one (n : ℕ) :
    sumNat (fun A : Mask n => if card A=1 then 1 else 0) = n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [sumNat, card, Bool.false_eq_true, ↓reduceIte, Nat.zero_add]
    have he : (fun A : Mask n => if 1+card A=1 then 1 else 0) =
        (fun A => if card A=0 then 1 else 0) := by
      funext A
      by_cases h : card A=0
      · rw [if_pos (by omega), if_pos h]
      · rw [if_neg (by omega), if_neg h]
    rw [he, ih, sumNat_card_zero]

theorem sumNat_card_full (n : ℕ) :
    sumNat (fun A : Mask n => if card A=n then 1 else 0) = 1 := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [sumNat, card, Bool.false_eq_true, ↓reduceIte, Nat.zero_add]
    have he : (fun A : Mask n => if card A=n+1 then 1 else 0) = (fun _ => 0) := by
      funext A
      rw [if_neg (by have h := card_le A; omega)]
    have ht : (fun A : Mask n => if 1+card A=n+1 then 1 else 0) =
        (fun A => if card A=n then 1 else 0) := by
      funext A
      by_cases h : card A=n
      · rw [if_pos (by omega), if_pos h]
      · rw [if_neg (by omega), if_neg h]
    rw [he, ht, sumNat_zero, ih, Nat.zero_add]

def isProper {n : ℕ} (A : Mask n) : Bool := decide (Proper A)
def size (n : ℕ) : ℕ := count (@isProper n)

theorem size_eq_sum (n : ℕ) :
    size n = sumNat (fun A : Mask n => if Proper A then 1 else 0) := by
  simp only [size, count, isProper, decide_eq_true_eq]

theorem size_add_excluded {n : ℕ} (hn : 2 ≤ n) : size n+n+2 = 2^n := by
  have he : (fun _ : Mask n => 1) = (fun A =>
      (if Proper A then 1 else 0) + (if card A=0 then 1 else 0) +
      (if card A=1 then 1 else 0) + (if card A=n then 1 else 0)) := by
    funext A
    have hc := card_le A
    by_cases h0 : card A=0
    · have hp : ¬ Proper A := fun h => by have hh := h.1; omega
      rw [if_neg hp, if_pos h0, if_neg (by omega), if_neg (by omega)]
    · by_cases h1 : card A=1
      · have hp : ¬ Proper A := fun h => by have hh := h.1; omega
        rw [if_neg hp, if_neg h0, if_pos h1, if_neg (by omega)]
      · by_cases hf : card A=n
        · have hp : ¬ Proper A := fun h => (Nat.ne_of_lt h.2) hf
          rw [if_neg hp, if_neg h0, if_neg h1, if_pos hf]
        · have hp : Proper A := ⟨by omega, by omega⟩
          rw [if_pos hp, if_neg h0, if_neg h1, if_neg hf]
  have h := sumNat_one n
  rw [he, sumNat_add, sumNat_add, sumNat_add, ← size_eq_sum,
    sumNat_card_zero, sumNat_card_one, sumNat_card_full] at h
  omega

theorem size_eq {n : ℕ} (hn : 2 ≤ n) : size n = 2^n-n-2 := by
  have h := size_add_excluded hn
  omega

def properEquivalence (n : ℕ) : Fin (size n) ≃ {A : Mask n // Proper A} where
  toFun i := ⟨(decode isProper i).val, by
    have h := (decode isProper i).property
    exact of_decide_eq_true h⟩
  invFun A := encode isProper ⟨A.val, decide_eq_true A.property⟩
  left_inv i := by exact encode_decode isProper i
  right_inv A := by
    apply Subtype.ext
    change (decode isProper (encode isProper ⟨A.val, decide_eq_true A.property⟩)).val = A.val
    exact congrArg (fun B : Selected (@isProper n) => B.val)
      (decode_encode isProper ⟨A.val, decide_eq_true A.property⟩)

end PHI1ACFree.ProperClusterIndex
