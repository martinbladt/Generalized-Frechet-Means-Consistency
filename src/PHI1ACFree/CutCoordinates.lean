module

public import PHI1ACFree.CutRoots
public import PHI1ACFree.PSDCoordinates

@[expose] public section

/-! # Actual finite real-coordinate factors, with no choice axiom

Positive square roots and their reciprocals are the native cut constructions.
The induction is on a finite matrix size; all scalar witnesses are eliminated
inside an existential proposition, never into a global selector.
-/

namespace PHI1ACFree.CutCoordinates

open PhiMeans.ChoiceFree
open PHI1Choice.FiniteGram
open PHI1ACFree.PSDGram

local instance : IsOrderedRing CutReal := CutScalars.orderedRing

theorem exists_gram_factor (em : ∀ P : Prop, P ∨ ¬P)
    {r : ℕ} (M : Fin r → Fin r → CutReal) (hM : PositiveSemidefinite M) :
    ∃ v : Fin r → Fin r → CutReal, ∀ i j, gram v i j = M i j :=
  PSDCoordinates.exists_gram_factor
    (CutScalars.zero_cases em) (CutScalars.square_positive em)
    (CutScalars.product_positive em) (CutRoots.positive_square_root_inverse em) M hM

theorem form_eq_coordinate_pairing {r d : ℕ} (M : Fin r → Fin r → CutReal)
    (v : Fin r → Fin d → CutReal) (hv : ∀ i j, gram v i j = M i j)
    (a b : Fin r → CutReal) :
    form M a b = dot (combine v a) (combine v b) := by
  rw [form_nested, dot_combine_both]
  apply congrArg (dot a)
  funext i
  rw [dot_comm]
  apply congrArg (dot b)
  funext j
  exact (hv i j).symm

/-- An actual finite coordinate realization simultaneously realizes every
bilinear combination, rather than only the matrix's individual entries. -/
theorem exists_factor_preserving_all_combinations (em : ∀ P : Prop, P ∨ ¬P)
    {r : ℕ} (M : Fin r → Fin r → CutReal) (hM : PositiveSemidefinite M) :
    ∃ v : Fin r → Fin r → CutReal,
      (∀ i j, gram v i j = M i j) ∧
      ∀ a b, dot (combine v a) (combine v b) = form M a b := by
  obtain ⟨v, hv⟩ := exists_gram_factor em M hM
  exact ⟨v, hv, fun a b => (form_eq_coordinate_pairing M v hv a b).symm⟩

end PHI1ACFree.CutCoordinates
