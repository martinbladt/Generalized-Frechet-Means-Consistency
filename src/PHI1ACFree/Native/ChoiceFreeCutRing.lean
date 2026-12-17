module

public import PHI1ACFree.Native.ChoiceFreeCutSignedProduct
public import Mathlib.Algebra.Ring.Hom.Defs

@[expose] public section

/-! # The commutative ring of bracketed cuts -/

namespace PhiMeans.ChoiceFree.BracketedReal

variable {Q : Type*} [Field Q] [LinearOrder Q] [IsStrictOrderedRing Q] [DenselyOrdered Q]

-- Use the additive order supplied by the strict order directly.
private local instance (priority := 2000) orderedAddMonoidOfStrictOrder : IsOrderedAddMonoid Q :=
  (IsStrictOrderedRing.toIsOrderedCancelAddMonoid (R := Q)).toIsOrderedAddMonoid

/-- The cut ring uses the existing additive group and the signed product. -/
instance : CommRing (BracketedReal Q) where
  __ := (inferInstance : AddCommGroup (BracketedReal Q))
  one := ofBase 1
  mul := signedMul
  mul_assoc := signedMul_assoc
  mul_comm := signedMul_comm
  zero_mul := zero_signedMul
  mul_zero := signedMul_zero
  one_mul := one_signedMul
  mul_one := signedMul_one
  left_distrib := signedMul_add
  right_distrib := add_signedMul

/-- The additive group underlying the cut ring is definitionally the original cut group. -/
theorem ring_toAddCommGroup :
    (inferInstance : CommRing (BracketedReal Q)).toRing.toAddCommGroup =
      BracketedReal.instAddCommGroup :=
  rfl

/-- The base-field embedding into bracketed cuts is a ring homomorphism. -/
def ofBaseRingHom : Q →+* BracketedReal Q where
  toFun := ofBase
  map_zero' := rfl
  map_one' := rfl
  map_add' := ofBase_add
  map_mul' := ofBase_mul

@[simp]
theorem ofBaseRingHom_apply (x : Q) : ofBaseRingHom x = ofBase x :=
  rfl

theorem ofBaseRingHom_injective : Function.Injective (ofBaseRingHom (Q := Q)) :=
  ofBase_injective

end PhiMeans.ChoiceFree.BracketedReal
