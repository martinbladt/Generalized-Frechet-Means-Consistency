module

public import PHI1ACFree.NormalizedCompletion
public import PHI1ACFree.MaskIndex
public import PHI1ACFree.PSDGram

@[expose] public section

namespace PHI1ACFree.IndexedCompletion
open MaskAlgebra TreeAtoms

section Algebra
variable {K : Type*} [CommRing K]

theorem dot_eq_finSum {r : ℕ} (a b : Fin r → K) :
    PHI1Choice.FiniteGram.dot a b = finSum (fun i => a i*b i) := by
  induction r with
  | zero => rfl
  | succ r ih =>
    change a 0*b 0 + PHI1Choice.FiniteGram.dot (fun i => a i.succ) (fun i => b i.succ) = _
    rw [ih]
    rfl

theorem finSum_atomSum_swap {r n : ℕ} (f : Fin r → Atom n → K) :
    finSum (fun i => atomSum (f i)) = atomSum (fun ω => finSum (fun i => f i ω)) := by
  induction r with
  | zero => exact (atomSum_zero n).symm
  | succ r ih =>
    change atomSum (f 0) + finSum (fun i => atomSum (f i.succ)) = _
    rw [ih, ← atomSum_add]
    rfl

theorem finSum_product {r s : ℕ} (a : Fin r → K) (b : Fin s → K) :
    finSum a * finSum b = finSum (fun i => finSum (fun j => a i*b j)) := by
  rw [← finSum_mul_right]
  apply congrArg finSum
  funext i
  exact (finSum_mul_left (a i) b).symm

def kernel {r n : ℕ} (v : Fin r → Atom n → K) (i j : Fin r) : K :=
  atomSum (fun ω => (weight ω : K) * (v i ω * v j ω))

theorem form_kernel {r n : ℕ} (v : Fin r → Atom n → K) (a : Fin r → K) :
    PSDGram.form (kernel v) a a =
      atomSum (fun ω => (weight ω : K) *
        (finSum (fun i => a i*v i ω) * finSum (fun i => a i*v i ω))) := by
  rw [PSDGram.form_nested, dot_eq_finSum]
  calc
    _ = finSum (fun i => finSum (fun j => atomSum (fun ω =>
        (weight ω : K) * ((a i*v i ω)*(a j*v j ω))))) := by
      apply congrArg finSum
      funext i
      rw [dot_eq_finSum, ← finSum_mul_left]
      apply congrArg finSum
      funext j
      unfold kernel
      rw [← atomSum_mul_right, ← atomSum_mul_left]
      apply congrArg atomSum
      funext ω
      ring
    _ = atomSum (fun ω => finSum (fun i => finSum (fun j =>
        (weight ω : K) * ((a i*v i ω)*(a j*v j ω))))) := by
      simp only [finSum_atomSum_swap]
    _ = _ := by
      apply congrArg atomSum
      funext ω
      rw [finSum_product]
      simp only [finSum_mul_left]

theorem form_scalar_matrix {r : ℕ} (c : K) (M : Fin r → Fin r → K) (a : Fin r → K) :
    PSDGram.form (fun i j => c*M i j) a a = c*PSDGram.form M a a := by
  rw [PSDGram.form_nested, PSDGram.form_nested]
  simp only [PHI1Choice.FiniteGram.dot_scale_left]
  rw [PHI1Choice.FiniteGram.dot_comm a (fun i => c * PHI1Choice.FiniteGram.dot (M i) a),
    PHI1Choice.FiniteGram.dot_scale_left,
    PHI1Choice.FiniteGram.dot_comm (fun i => PHI1Choice.FiniteGram.dot (M i) a) a]

end Algebra

open PhiMeans.ChoiceFree
local instance : IsOrderedRing CutReal := CutScalars.orderedRing

def familyMatrix {r n : ℕ} (f : Fin r → Mask n) (i j : Fin r) : CutReal :=
  NormalizedCompletion.completion (f i) (f j)

theorem familyMatrix_kernel {r n : ℕ} (f : Fin r → Mask n) :
    familyMatrix f = fun i j => NormalizedCompletion.globalScale n *
      kernel (fun k ω => NormalizedCompletion.diagonalScale (f k) * feature (f k) ω) i j := by
  funext i j
  unfold familyMatrix NormalizedCompletion.completion scaledGram kernel gram
  rw [← atomSum_mul_left, ← atomSum_mul_left]
  apply congrArg atomSum
  funext ω
  ring

/-- Any explicitly indexed family of clusters has a positive-semidefinite
completion matrix. No all-mask summation transport or chosen basis occurs. -/
theorem familyMatrix_psd (em : ∀ P : Prop, P ∨ ¬P) {r n : ℕ}
    (hn : 2 ≤ n) (f : Fin r → Mask n) : PSDGram.PositiveSemidefinite (familyMatrix f) := by
  constructor
  · intro i j
    exact NormalizedCompletion.completion_symmetric (f i) (f j)
  · intro a
    rw [familyMatrix_kernel, form_scalar_matrix, form_kernel]
    apply mul_nonneg
    · exact (NormalizedCompletion.natInverse_positive
        (NormalizedCompletion.weightDenominator_positive hn)).le
    · apply Partial.atomSum_nonnegative
      intro ω
      exact mul_nonneg (Partial.natCast_nonnegative (weight ω))
        (Partial.square_nonnegative (CutAtomCompletion.positiveScalars em) _)

/-- The complete finite matrix is indexed by the recursively computed `2^n`. -/
def matrix (n : ℕ) : Fin (MaskIndex.size n) → Fin (MaskIndex.size n) → CutReal :=
  familyMatrix MaskIndex.decode

theorem matrix_psd (em : ∀ P : Prop, P ∨ ¬P) {n : ℕ} (hn : 2 ≤ n) :
    PSDGram.PositiveSemidefinite (matrix n) := familyMatrix_psd em hn _

theorem matrix_on_masks {n : ℕ} (A B : Mask n) :
    matrix n (MaskIndex.encode A) (MaskIndex.encode B) = NormalizedCompletion.completion A B := by
  unfold matrix familyMatrix
  rw [MaskIndex.decode_encode, MaskIndex.decode_encode]

end PHI1ACFree.IndexedCompletion
