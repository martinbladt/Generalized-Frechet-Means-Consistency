module

public import PHI1ACFree.PSDQuotient
public import Mathlib.Algebra.Module.Defs

@[expose] public section

/-! # Explicit finite generation and module laws for the matrix quotient -/

namespace PHI1ACFree.PSDModule

open PHI1Choice.FiniteGram
open PHI1Equivariance.PermutationRepresentation
open PHI1ACFree.PSDGram
open PHI1ACFree.PSDQuotient

variable {K : Type*} [CommRing K] {r : ℕ}

instance quotientZero (M : Fin r → Fin r → K) : Zero (Space M) := ⟨zeroPoint M⟩
instance quotientAdd (M : Fin r → Fin r → K) : Add (Space M) := ⟨add M⟩
instance quotientNeg (M : Fin r → Fin r → K) : Neg (Space M) := ⟨smul M (-1)⟩

instance quotientAddCommGroup (M : Fin r → Fin r → K) : AddCommGroup (Space M) where
  add := add M
  zero := zeroPoint M
  neg := smul M (-1)
  add_assoc := PSDQuotient.add_assoc M
  add_comm := PSDQuotient.add_comm M
  zero_add := PSDQuotient.zero_add M
  add_zero x := (PSDQuotient.add_comm M x (zeroPoint M)).trans (PSDQuotient.zero_add M x)
  neg_add_cancel := neg_add M
  nsmul := nsmulRec
  zsmul := zsmulRec

instance quotientModule (M : Fin r → Fin r → K) : Module K (Space M) where
  smul := smul M
  one_smul x := by
    refine Quotient.inductionOn x ?_
    intro a
    change point M (scale 1 a) = point M a
    apply congrArg (point M)
    funext i
    exact one_mul (a i)
  mul_smul s t x := by
    refine Quotient.inductionOn x ?_
    intro a
    change point M (scale (s*t) a) = point M (scale s (scale t a))
    apply congrArg (point M)
    funext i
    exact mul_assoc s t (a i)
  smul_zero t := by
    change point M (scale t 0) = point M 0
    apply congrArg (point M)
    funext i
    exact mul_zero t
  smul_add t x y := by
    refine Quotient.inductionOn₂ x y ?_
    intro a b
    change point M (scale t (a+b)) = point M (scale t a + scale t b)
    apply congrArg (point M)
    funext i
    exact mul_add t (a i) (b i)
  zero_smul x := by
    refine Quotient.inductionOn x ?_
    intro a
    change point M (scale 0 a) = point M 0
    apply congrArg (point M)
    funext i
    exact zero_mul (a i)
  add_smul s t x := by
    refine Quotient.inductionOn x ?_
    intro a
    change point M (scale (s+t) a) = point M (scale s a + scale t a)
    apply congrArg (point M)
    funext i
    exact add_mul s t (a i)

def combination (M : Fin r → Fin r → K) :
    {m : ℕ} → (Fin m → Space M) → (Fin m → K) → Space M
  | 0, _, _ => 0
  | m+1, v, a => a 0 • v 0 + combination M (fun i : Fin m => v i.succ)
      (fun i : Fin m => a i.succ)

theorem combination_points (M : Fin r → Fin r → K) {m : ℕ}
    (v : Fin m → Fin r → K) (a : Fin m → K) :
    combination M (fun i => point M (v i)) a = point M (combine v a) := by
  induction m with
  | zero => rfl
  | succ m ih =>
    change add M (smul M (a 0) (point M (v 0)))
      (combination M (fun i : Fin m => point M (v i.succ)) (fun i : Fin m => a i.succ)) = _
    rw [ih, smul_points, add_points]
    rfl

theorem combine_units (a : Fin r → K) : combine (unitCoefficient (K := K)) a = a := by
  funext j
  rw [combine_apply]
  have he : (fun i : Fin r => unitCoefficient (K := K) i j) = unitCoefficient j := by
    funext i
    simp only [unitCoefficient, eq_comm]
  rw [he, dot_unit_right]

/-- Each quotient class has a finite expression in the distinguished generators.
This theorem is an existential statement, not a representative selector. -/
theorem generated_by_basisPoints (M : Fin r → Fin r → K) (x : Space M) :
    ∃ a : Fin r → K, combination M (basisPoint M) a = x := by
  refine Quotient.inductionOn x ?_
  intro a
  refine ⟨a, ?_⟩
  change combination M (fun i => point M (unitCoefficient i)) a = point M a
  rw [combination_points, combine_units]

theorem pairing_add_left (M : Fin r → Fin r → K) (hM : Symmetric M)
    (x y z : Space M) : pairing M hM (x+y) z = pairing M hM x z + pairing M hM y z :=
  pairing_add M hM x y z

theorem pairing_smul_left (M : Fin r → Fin r → K) (hM : Symmetric M)
    (t : K) (x y : Space M) : pairing M hM (t • x) y = t * pairing M hM x y :=
  pairing_smul M hM t x y

end PHI1ACFree.PSDModule
