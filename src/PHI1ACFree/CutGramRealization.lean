module

public import PHI1ACFree.CutScalars
public import PHI1ACFree.PSDModule
public import PHI1ACFree.PSDPermutations

@[expose] public section

/-! # Gram realization over the actual native real numbers

These endpoints instantiate the algebra with the explicitly constructed
rational quotient and Dedekind-cut ring. They are not generic scalar
theorems renamed as ordinary-real results. Excluded middle is displayed as
a Prop-valued premise and is used only in proofs of definiteness.

The constructed target is a finitely generated positive-definite paired
module. A separate coordinate-factor theorem is still required to identify
it with a specified Euclidean coordinate space of minimal dimension.
-/

namespace PHI1ACFree.CutGramRealization

open PhiMeans.ChoiceFree
open PHI1Choice.FiniteGram
open PHI1ACFree.PSDGram
open PHI1ACFree.PSDQuotient

local instance : IsOrderedRing CutReal := CutScalars.orderedRing

variable {r : ℕ}

theorem quadratic_zero_iff_matrix_kernel
    (em : ∀ P : Prop, P ∨ ¬P) (M : Fin r → Fin r → CutReal)
    (hM : PositiveSemidefinite M) (a : Fin r → CutReal) :
    form M a a = 0 ↔ combine M a = 0 :=
  PSDGram.quadratic_zero_iff_matrix_kernel_of_zero_cases
    (CutScalars.zero_cases em) (CutScalars.square_positive em)
    (CutScalars.product_positive em) M hM a

theorem prescribed_gram (M : Fin r → Fin r → CutReal) (hM : Symmetric M)
    (i j : Fin r) : pairing M hM (basisPoint M i) (basisPoint M j) = M i j :=
  pairing_basisPoints M hM i j

theorem pairing_nonnegative (M : Fin r → Fin r → CutReal)
    (hM : PositiveSemidefinite M) (x : Space M) : 0 ≤ pairing M hM.1 x x :=
  pairing_self_nonnegative M hM x

theorem pairing_zero_iff (em : ∀ P : Prop, P ∨ ¬P)
    (M : Fin r → Fin r → CutReal) (hM : PositiveSemidefinite M) (x : Space M) :
    pairing M hM.1 x x = 0 ↔ x = zeroPoint M :=
  pairing_self_zero_iff_of_zero_cases
    (CutScalars.zero_cases em) (CutScalars.square_positive em)
    (CutScalars.product_positive em) M hM x

theorem pairing_positive (em : ∀ P : Prop, P ∨ ¬P)
    (M : Fin r → Fin r → CutReal) (hM : PositiveSemidefinite M)
    (x : Space M) (hx : x ≠ zeroPoint M) : 0 < pairing M hM.1 x x := by
  apply lt_of_le_of_ne (pairing_nonnegative M hM x)
  intro he
  exact hx ((pairing_zero_iff em M hM x).mp he.symm)

theorem finitely_generated (M : Fin r → Fin r → CutReal) (x : Space M) :
    ∃ a : Fin r → CutReal, PSDModule.combination M (basisPoint M) a = x :=
  PSDModule.generated_by_basisPoints M x

theorem coefficient_collision_iff (em : ∀ P : Prop, P ∨ ¬P)
    (M : Fin r → Fin r → CutReal) (hM : PositiveSemidefinite M)
    (a b : Fin r → CutReal) :
    form M (a-b) (a-b) = 0 ↔ point M a = point M b :=
  point_difference_zero_iff_of_zero_cases
    (CutScalars.zero_cases em) (CutScalars.square_positive em)
    (CutScalars.product_positive em) M hM a b

/-- The full canonical quotient action is realized on the actual native real
module, without an assumed coordinate factor or chosen isometries. -/
theorem exact_generator_symmetry (M : Fin r → Fin r → CutReal)
    (hM : Symmetric M) (σ : Equiv.Perm (Fin r)) :
    (∃ R : Space M ≃ Space M,
      (∀ x y, pairing M hM (R x) (R y) = pairing M hM x y) ∧
      ∀ i, R (basisPoint M i) = basisPoint M (σ i)) ↔
      PSDPermutations.Invariant M σ :=
  PSDPermutations.permutation_realizable_iff M hM σ

theorem canonical_symmetry_unique (M : Fin r → Fin r → CutReal)
    (hM : Symmetric M) (σ : Equiv.Perm (Fin r))
    (hσ : PSDPermutations.Invariant M σ) (R : Space M → Space M)
    (hinner : ∀ x y, pairing M hM (R x) (R y) = pairing M hM x y)
    (hgen : ∀ i, R (basisPoint M i) = basisPoint M (σ i)) :
    R = PSDPermutations.action M σ hσ :=
  PSDPermutations.action_unique M hM σ hσ R hinner hgen

end PHI1ACFree.CutGramRealization
