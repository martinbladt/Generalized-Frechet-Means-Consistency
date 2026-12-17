module

public import PHI1ACFree.MaskStructure

@[expose] public section

namespace PHI1ACFree.MaskIndex
open MaskAlgebra

/-- The cardinal is computed alongside the Boolean recursion. -/
def size : ℕ → ℕ
  | 0 => 1
  | n+1 => size n + size n

theorem size_eq_pow (n : ℕ) : size n = 2^n := by
  induction n with
  | zero => rfl
  | succ n ih => rw [size, ih, Nat.pow_succ]; omega

def encode : {n : ℕ} → Mask n → Fin (size n)
  | 0, _ => ⟨0, by decide⟩
  | n+1, A => if A.1 then (encode A.2).natAdd (size n) else (encode A.2).castAdd (size n)

def decode : {n : ℕ} → Fin (size n) → Mask n
  | 0, _ => PUnit.unit
  | n+1, i => Fin.addCases (fun j => (false, decode j)) (fun j => (true, decode j)) i

theorem decode_encode {n : ℕ} (A : Mask n) : decode (encode A) = A := by
  induction n with
  | zero => cases A; rfl
  | succ n ih =>
    rcases A with ⟨b, A⟩
    cases b
    · rw [encode, if_neg Bool.false_ne_true, decode, Fin.addCases_left]
      change (false, decode (encode A)) = (false, A)
      rw [ih]
    · rw [encode, if_pos rfl, decode, Fin.addCases_right]
      change (true, decode (encode A)) = (true, A)
      rw [ih]

theorem encode_decode {n : ℕ} (i : Fin (size n)) : encode (decode i) = i := by
  induction n with
  | zero =>
    apply Fin.ext
    have hi := i.isLt
    change i.val < 1 at hi
    change 0 = i.val
    omega
  | succ n ih =>
    refine Fin.addCases (fun j => ?_) (fun j => ?_) i
    · rw [decode, Fin.addCases_left]
      change (encode (decode j)).castAdd (size n) = j.castAdd (size n)
      rw [ih]
    · rw [decode, Fin.addCases_right]
      change (encode (decode j)).natAdd (size n) = j.natAdd (size n)
      rw [ih]

def equivalence (n : ℕ) : Fin (size n) ≃ Mask n where
  toFun := decode
  invFun := encode
  left_inv := encode_decode
  right_inv := decode_encode

theorem encode_injective (n : ℕ) : Function.Injective (@encode n) := by
  intro A B h
  calc
    A = decode (encode A) := (decode_encode A).symm
    _ = decode (encode B) := congrArg decode h
    _ = B := decode_encode B

end PHI1ACFree.MaskIndex
