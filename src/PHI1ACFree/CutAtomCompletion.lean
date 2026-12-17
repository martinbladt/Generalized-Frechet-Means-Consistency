module

public import PHI1ACFree.PartialAtomForm
public import PHI1ACFree.CutScalars

@[expose] public section

namespace PHI1ACFree.CutAtomCompletion
open PhiMeans.ChoiceFree
open MaskAlgebra TreeAtoms

local instance : IsOrderedRing CutReal := CutScalars.orderedRing

theorem one_positive : (0 : CutReal) < 1 := by
  have hle : (0 : CutReal) ≤ 1 :=
    BracketedReal.ofBase_le_iff.mpr (zero_le_one : (0 : ConstructiveRational) ≤ 1)
  apply lt_of_le_of_ne hle
  intro h
  exact ConstructiveRational.one_ne_zero (BracketedReal.ofBase_injective h.symm)

theorem positiveScalars (em : ∀ P : Prop, P ∨ ¬ P) : Partial.PositiveScalars CutReal where
  zero_cases := CutScalars.zero_cases em
  square_positive := CutScalars.square_positive em
  product_positive := CutScalars.product_positive em
  one_positive := one_positive

/-- The actual integer atom completion is positive definite over the native
cut reals. Its only logical input is propositional excluded middle. -/
theorem gram_positive (em : ∀ P : Prop, P ∨ ¬ P) {n : ℕ} (hn : 2 ≤ n)
    (a : Mask n → CutReal) (ha : ProperSupport a) (hne : a ≠ 0) :
    0 < quadratic gram a :=
  Partial.gram_positive (positiveScalars em) hn a ha hne

theorem gram_nonnegative (em : ∀ P : Prop, P ∨ ¬ P) {n : ℕ}
    (a : Mask n → CutReal) : 0 ≤ quadratic gram a := by
  rw [quadratic_gram_eq_energy]
  exact Partial.energy_nonnegative (positiveScalars em) a

theorem nested_entry {n : ℕ} {A B : Mask n} (hn : 0 < n)
    (ha : 0 < card A) (hb : 0 < card B) (h : Below A B) :
    (gram A B : CutReal) = (2 : CutReal)^(n-1) * 2 * (n.choose 2 : CutReal) *
      ((n.choose 2 : CutReal) * ((card A).choose 2 : CutReal) -
        ((card A).choose 2 : CutReal) * ((card B).choose 2 : CutReal)) :=
  TreeAtoms.gram_nested hn ha hb h

theorem disjoint_entry {n : ℕ} {A B : Mask n} (hn : 0 < n)
    (ha : 0 < card A) (hb : 0 < card B) (h : DisjointMasks A B) :
    (gram A B : CutReal) = (2 : CutReal)^(n-1) * 2 * (n.choose 2 : CutReal) *
      (- ((card A).choose 2 : CutReal) * ((card B).choose 2 : CutReal)) :=
  TreeAtoms.gram_disjoint hn ha hb h

end PHI1ACFree.CutAtomCompletion
