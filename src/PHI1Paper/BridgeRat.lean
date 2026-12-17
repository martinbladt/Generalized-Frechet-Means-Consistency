module

public import PHI1ACFree.Native.ChoiceFreeRational
public import Mathlib.Algebra.Order.Ring.Rat
public import Mathlib.Data.Rat.Cast.Order
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Ring

@[expose] public section

/-! # The constructive rationals are the rational numbers

`ConstructiveRational` is the quotient of integer fractions used by the choice-free core.
This module gives the order and ring isomorphism with Mathlib's `ℚ`. It is the first step of the
bridge between the cut reals of the core and Mathlib's real numbers.
-/

namespace PHI1Paper.Bridge

open PhiMeans.ChoiceFree

/-- The rational number of a constructive rational. -/
def toRat : ConstructiveRational → ℚ :=
  Quotient.lift (fun f : Fraction => (f.num : ℚ) / (f.den : ℚ)) (by
    intro a b h
    have ha : (a.den : ℚ) ≠ 0 := by exact_mod_cast a.den_pos.ne'
    have hb : (b.den : ℚ) ≠ 0 := by exact_mod_cast b.den_pos.ne'
    have h' : (a.num : ℚ) * b.den = b.num * a.den := by exact_mod_cast h
    exact (div_eq_div_iff ha hb).mpr h')

theorem toRat_mk (f : Fraction) : toRat (ConstructiveRational.mk f) = (f.num : ℚ) / (f.den : ℚ) :=
  rfl

/-- The constructive rational of a rational number. -/
def ofRat (q : ℚ) : ConstructiveRational :=
  ConstructiveRational.mk ⟨q.num, q.den, by exact_mod_cast q.den_pos⟩

theorem toRat_ofRat (q : ℚ) : toRat (ofRat q) = q := by
  change (q.num : ℚ) / ((q.den : ℤ) : ℚ) = q
  have : ((q.den : ℤ) : ℚ) = (q.den : ℚ) := by norm_cast
  rw [this]
  exact Rat.num_div_den q

theorem toRat_surjective : Function.Surjective toRat := fun q => ⟨ofRat q, toRat_ofRat q⟩

theorem toRat_zero : toRat 0 = 0 := by
  change ((0 : ℤ) : ℚ) / ((1 : ℤ) : ℚ) = 0
  simp

theorem toRat_one : toRat 1 = 1 := by
  change ((1 : ℤ) : ℚ) / ((1 : ℤ) : ℚ) = 1
  simp

theorem toRat_add (a b : ConstructiveRational) : toRat (a + b) = toRat a + toRat b := by
  refine Quotient.inductionOn₂ a b ?_
  intro x y
  change (((x.num * y.den + y.num * x.den : ℤ) : ℚ)) / ((x.den * y.den : ℤ) : ℚ) =
    (x.num : ℚ) / (x.den : ℚ) + (y.num : ℚ) / (y.den : ℚ)
  have hx : ((x.den : ℤ) : ℚ) ≠ 0 := by exact_mod_cast x.den_pos.ne'
  have hy : ((y.den : ℤ) : ℚ) ≠ 0 := by exact_mod_cast y.den_pos.ne'
  push_cast
  field_simp

theorem toRat_neg (a : ConstructiveRational) : toRat (-a) = -toRat a := by
  refine Quotient.inductionOn a ?_
  intro x
  change (((-x.num : ℤ) : ℚ)) / ((x.den : ℤ) : ℚ) = -((x.num : ℚ) / (x.den : ℚ))
  push_cast
  ring

theorem toRat_mul (a b : ConstructiveRational) : toRat (a * b) = toRat a * toRat b := by
  refine Quotient.inductionOn₂ a b ?_
  intro x y
  change (((x.num * y.num : ℤ) : ℚ)) / ((x.den * y.den : ℤ) : ℚ) =
    ((x.num : ℚ) / (x.den : ℚ)) * ((y.num : ℚ) / (y.den : ℚ))
  push_cast
  rw [mul_div_mul_comm]

theorem toRat_sub (a b : ConstructiveRational) : toRat (a - b) = toRat a - toRat b := by
  rw [sub_eq_add_neg, toRat_add, toRat_neg, sub_eq_add_neg]

theorem toRat_le {a b : ConstructiveRational} : toRat a ≤ toRat b ↔ a ≤ b := by
  refine Quotient.inductionOn₂ a b ?_
  intro x y
  have hx : (0 : ℚ) < (x.den : ℚ) := by exact_mod_cast x.den_pos
  have hy : (0 : ℚ) < (y.den : ℚ) := by exact_mod_cast y.den_pos
  change ((x.num : ℚ) / (x.den : ℚ) ≤ (y.num : ℚ) / (y.den : ℚ)) ↔
    ConstructiveRational.mk x ≤ ConstructiveRational.mk y
  rw [ConstructiveRational.mk_le_mk, div_le_div_iff₀ hx hy]
  change _ ↔ x.num * y.den ≤ y.num * x.den
  constructor
  · intro h; exact_mod_cast h
  · intro h; exact_mod_cast h

theorem toRat_lt {a b : ConstructiveRational} : toRat a < toRat b ↔ a < b := by
  rw [lt_iff_le_not_ge, lt_iff_le_not_ge, toRat_le, toRat_le]

theorem toRat_injective : Function.Injective toRat := by
  intro a b h
  exact ConstructiveRational.le_antisymm (toRat_le.mp h.le) (toRat_le.mp h.ge)

theorem ofRat_toRat (a : ConstructiveRational) : ofRat (toRat a) = a :=
  toRat_injective (toRat_ofRat _)

end PHI1Paper.Bridge
