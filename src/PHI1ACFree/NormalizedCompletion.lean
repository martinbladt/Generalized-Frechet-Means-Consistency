module

public import PHI1ACFree.CutAtomCompletion
public import PHI1ACFree.ScaledAtomForm

@[expose] public section

namespace PHI1ACFree.NormalizedCompletion
open PhiMeans.ChoiceFree
open MaskAlgebra TreeAtoms

local instance : IsOrderedRing CutReal := CutScalars.orderedRing
local instance (priority := 2000) : Nontrivial ConstructiveRational :=
  (inferInstance : IsStrictOrderedRing ConstructiveRational).toNontrivial
local instance (priority := 2000) : Inv ConstructiveRational :=
  (inferInstance : Field ConstructiveRational).toDivisionRing.toDivInvMonoid.toInv
local instance (priority := 2000) : IsOrderedRing ConstructiveRational := explicitOrderedRing

theorem ofBase_natCast (m : ℕ) :
    BracketedReal.ofBase (m : ConstructiveRational) = (m : CutReal) := by
  induction m with
  | zero => rfl
  | succ m ih => rw [Nat.cast_succ, BracketedReal.ofBase_add, ih, Nat.cast_succ]; rfl

/-- Inversion is performed on the explicit rational quotient, then embedded
as a cut. There is no inverse-selection function on arbitrary real cuts. -/
def natInverse (m : ℕ) : CutReal :=
  BracketedReal.ofBase ((m : ConstructiveRational)⁻¹)

theorem natInverse_cancel {m : ℕ} (hm : 0 < m) :
    (m : CutReal) * natInverse m = 1 := by
  have hp : (0 : ConstructiveRational) < (m : ConstructiveRational) :=
    nat_cast_pos_explicit hm
  rw [← ofBase_natCast m]
  change BracketedReal.ofBase (m : ConstructiveRational) *
    BracketedReal.ofBase ((m : ConstructiveRational)⁻¹) = BracketedReal.ofBase 1
  rw [← BracketedReal.ofBase_mul, mul_inv_cancel₀ hp.ne']

theorem natInverse_positive {m : ℕ} (hm : 0 < m) : 0 < natInverse m := by
  have hp : (0 : ConstructiveRational) < (m : ConstructiveRational) :=
    nat_cast_pos_explicit hm
  have hi : (0 : ConstructiveRational) < (m : ConstructiveRational)⁻¹ := by
    apply lt_of_not_ge
    intro h
    have hh := mul_le_mul_of_nonneg_left h hp.le
    rw [mul_inv_cancel₀ hp.ne', mul_zero] at hh
    exact (not_le_of_gt (zero_lt_one_explicit : (0 : ConstructiveRational) < 1)) hh
  apply lt_of_le_of_ne (BracketedReal.ofBase_le_iff.mpr hi.le)
  intro he
  exact hi.ne (BracketedReal.ofBase_injective he)

theorem nat_left_cancel {m : ℕ} (hm : 0 < m) {x y : CutReal}
    (h : (m : CutReal)*x = (m : CutReal)*y) : x=y := by
  have hc : natInverse m * (m : CutReal) = 1 := by
    rw [mul_comm, natInverse_cancel hm]
  calc
    x = natInverse m * ((m : CutReal)*x) := by rw [← mul_assoc, hc, one_mul]
    _ = natInverse m * ((m : CutReal)*y) := congrArg (fun z => natInverse m*z) h
    _ = y := by rw [← mul_assoc, hc, one_mul]

theorem choose_two_strict {a n : ℕ} (ha : 2 ≤ a) (han : a < n) :
    a.choose 2 < n.choose 2 := by
  have hlt : a*(a-1) < a*(n-1) :=
    Nat.mul_lt_mul_of_pos_left (by omega) (by omega)
  have hle : a*(n-1) ≤ n*(n-1) := Nat.mul_le_mul_right (n-1) (Nat.le_of_lt han)
  have h := Nat.lt_of_lt_of_le hlt hle
  rw [two_choose_two a, two_choose_two n] at h
  omega

def denominator {n : ℕ} (A : Mask n) : ℕ := n.choose 2 - (card A).choose 2

theorem denominator_positive {n : ℕ} {A : Mask n} (hA : Proper A) :
    0 < denominator A := Nat.sub_pos_of_lt (choose_two_strict hA.1 hA.2)

def weightDenominator (n : ℕ) : ℕ := 2^(n-1) * 2 * n.choose 2 * n.choose 2

theorem weightDenominator_positive {n : ℕ} (hn : 2 ≤ n) : 0 < weightDenominator n :=
  Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (Nat.two_pow_pos _) (by decide))
    (Nat.choose_pos hn)) (Nat.choose_pos hn)

def globalScale (n : ℕ) : CutReal := natInverse (weightDenominator n)
def diagonalScale {n : ℕ} (A : Mask n) : CutReal := natInverse (denominator A)

def completion {n : ℕ} (A B : Mask n) : CutReal :=
  scaledGram (globalScale n) diagonalScale A B

theorem completion_symmetric {n : ℕ} (A B : Mask n) : completion A B = completion B A :=
  scaledGram_symmetric _ _ A B

theorem completion_positive (em : ∀ P : Prop, P ∨ ¬P) {n : ℕ} (hn : 2 ≤ n)
    (a : Mask n → CutReal) (ha : ProperSupport a) (hne : a ≠ 0) :
    0 < quadratic completion a :=
  scaledGram_positive (CutAtomCompletion.positiveScalars em) hn _
    (natInverse_positive (weightDenominator_positive hn)) _
    (fun _ hA => natInverse_positive (denominator_positive hA)) a ha hne

theorem normalization_identity {n : ℕ} (hn : 2 ≤ n) {A B : Mask n}
    (hA : Proper A) (hB : Proper B) :
    (weightDenominator n : CutReal) * (denominator A : CutReal) *
      (denominator B : CutReal) * completion A B = gram A B := by
  unfold completion scaledGram globalScale diagonalScale
  calc
    _ = ((weightDenominator n : CutReal)*natInverse (weightDenominator n)) *
        ((denominator A : CutReal)*natInverse (denominator A)) *
        ((denominator B : CutReal)*natInverse (denominator B)) * gram A B := by ring
    _ = _ := by
      rw [natInverse_cancel (weightDenominator_positive hn),
        natInverse_cancel (denominator_positive hA), natInverse_cancel (denominator_positive hB)]
      ring

theorem nested_entry_cleared {n : ℕ} (hn : 2 ≤ n) {A B : Mask n}
    (hA : Proper A) (hB : Proper B) (h : Below A B) :
    (n.choose 2 : CutReal) * (denominator A : CutReal) * (denominator B : CutReal) *
      completion A B = (n.choose 2 : CutReal) * ((card A).choose 2 : CutReal) -
        ((card A).choose 2 : CutReal)*((card B).choose 2 : CutReal) := by
  let f : ℕ := 2^(n-1)*2*n.choose 2
  have hf : 0 < f := Nat.mul_pos (Nat.mul_pos (Nat.two_pow_pos _) (by decide)) (Nat.choose_pos hn)
  apply nat_left_cancel hf
  calc
    _ = (weightDenominator n : CutReal) * (denominator A : CutReal) *
        (denominator B : CutReal) * completion A B := by
      simp only [f, weightDenominator, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat]
      ring
    _ = gram A B := normalization_identity hn hA hB
    _ = _ := by
      rw [gram_nested (by omega) (by have := hA.1; omega) (by have := hB.1; omega) h]
      simp only [f, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat]

theorem disjoint_entry_cleared {n : ℕ} (hn : 2 ≤ n) {A B : Mask n}
    (hA : Proper A) (hB : Proper B) (h : DisjointMasks A B) :
    (n.choose 2 : CutReal) * (denominator A : CutReal) * (denominator B : CutReal) *
      completion A B = - ((card A).choose 2 : CutReal)*((card B).choose 2 : CutReal) := by
  let f : ℕ := 2^(n-1)*2*n.choose 2
  have hf : 0 < f := Nat.mul_pos (Nat.mul_pos (Nat.two_pow_pos _) (by decide)) (Nat.choose_pos hn)
  apply nat_left_cancel hf
  calc
    _ = (weightDenominator n : CutReal) * (denominator A : CutReal) *
        (denominator B : CutReal) * completion A B := by
      simp only [f, weightDenominator, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat]
      ring
    _ = gram A B := normalization_identity hn hA hB
    _ = _ := by
      rw [gram_disjoint (by omega) (by have := hA.1; omega) (by have := hB.1; omega) h]
      simp only [f, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat]

end PHI1ACFree.NormalizedCompletion
