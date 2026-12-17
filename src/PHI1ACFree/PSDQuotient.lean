module

public import PHI1ACFree.PSDGram

@[expose] public section

/-! # The canonical realization of a positive-semidefinite matrix

The carrier is the literal quotient by the matrix kernel. Its pairing has
the original matrix as the Gram matrix of its distinguished generators.
No coordinate factor, basis, or representative-selection function is input.
-/

namespace PHI1ACFree.PSDQuotient

open PHI1Choice.FiniteGram
open PHI1Equivariance.GramQuotient
open PHI1Equivariance.PermutationRepresentation
open PHI1ACFree.PSDGram

variable {K : Type*} [CommRing K] {r : ℕ}

abbrev Space (M : Fin r → Fin r → K) := GramSpan M

def point (M : Fin r → Fin r → K) (a : Fin r → K) : Space M := classOf M a

def zeroPoint (M : Fin r → Fin r → K) : Space M := point M 0

def basisPoint (M : Fin r → Fin r → K) (i : Fin r) : Space M :=
  point M (unitCoefficient i)

theorem point_eq_iff (M : Fin r → Fin r → K) (a b : Fin r → K) :
    point M a = point M b ↔ combine M a = combine M b := by
  constructor
  · intro h
    exact congrArg (realize M) h
  · intro h
    exact Quotient.sound h

def pairing (M : Fin r → Fin r → K) (hM : Symmetric M) (x y : Space M) : K :=
  Quotient.liftOn₂ x y (form M) (by
    intro a b c d hac hbd
    calc
      form M a b = form M c b := congrArg (fun z => dot z b) hac
      _ = form M b c := form_symmetric M hM c b
      _ = form M d c := congrArg (fun z => dot z c) hbd
      _ = form M c d := form_symmetric M hM d c)

theorem pairing_points (M : Fin r → Fin r → K) (hM : Symmetric M)
    (a b : Fin r → K) : pairing M hM (point M a) (point M b) = form M a b := rfl

theorem pairing_symmetric (M : Fin r → Fin r → K) (hM : Symmetric M)
    (x y : Space M) : pairing M hM x y = pairing M hM y x := by
  refine Quotient.inductionOn₂ x y ?_
  exact form_symmetric M hM

theorem pairing_basisPoints (M : Fin r → Fin r → K) (hM : Symmetric M)
    (i j : Fin r) : pairing M hM (basisPoint M i) (basisPoint M j) = M i j :=
  form_unit M i j

theorem combine_add (M : Fin r → Fin r → K) (a b : Fin r → K) :
    combine M (a+b) = combine M a + combine M b := by
  funext j
  rw [combine_apply, Pi.add_apply, combine_apply, combine_apply, dot_add_left]

theorem combine_scale (M : Fin r → Fin r → K) (t : K) (a : Fin r → K) :
    combine M (scale t a) = scale t (combine M a) := by
  funext j
  rw [combine_apply]
  change dot (fun i => t*a i) (fun i => M i j) = t*combine M a j
  rw [dot_scale_left, combine_apply]

def add (M : Fin r → Fin r → K) (x y : Space M) : Space M :=
  Quotient.liftOn₂ x y (fun a b => point M (a+b)) (by
    intro a b c d hac hbd
    apply Quotient.sound
    change combine M (a+b) = combine M (c+d)
    rw [combine_add, combine_add, hac, hbd])

def smul (M : Fin r → Fin r → K) (t : K) (x : Space M) : Space M :=
  Quotient.liftOn x (fun a => point M (scale t a)) (by
    intro a b hab
    apply Quotient.sound
    change combine M (scale t a) = combine M (scale t b)
    rw [combine_scale, combine_scale, hab])

theorem add_points (M : Fin r → Fin r → K) (a b : Fin r → K) :
    add M (point M a) (point M b) = point M (a+b) := rfl

theorem smul_points (M : Fin r → Fin r → K) (t : K) (a : Fin r → K) :
    smul M t (point M a) = point M (scale t a) := rfl

theorem add_assoc (M : Fin r → Fin r → K) (x y z : Space M) :
    add M (add M x y) z = add M x (add M y z) := by
  refine Quotient.inductionOn₃ x y z ?_
  intro a b c
  change point M ((a+b)+c) = point M (a+(b+c))
  rw [_root_.add_assoc]

theorem add_comm (M : Fin r → Fin r → K) (x y : Space M) :
    add M x y = add M y x := by
  refine Quotient.inductionOn₂ x y ?_
  intro a b
  change point M (a+b) = point M (b+a)
  rw [_root_.add_comm]

theorem zero_add (M : Fin r → Fin r → K) (x : Space M) :
    add M (zeroPoint M) x = x := by
  refine Quotient.inductionOn x ?_
  intro a
  change point M (0+a) = point M a
  rw [_root_.zero_add]

theorem neg_add (M : Fin r → Fin r → K) (x : Space M) :
    add M (smul M (-1) x) x = zeroPoint M := by
  refine Quotient.inductionOn x ?_
  intro a
  change point M (scale (-1) a + a) = point M 0
  apply congrArg (point M)
  funext i
  simp only [Pi.add_apply, scale, neg_one_mul, neg_add_cancel, Pi.zero_apply]

theorem pairing_add (M : Fin r → Fin r → K) (hM : Symmetric M)
    (x y z : Space M) :
    pairing M hM (add M x y) z = pairing M hM x z + pairing M hM y z := by
  refine Quotient.inductionOn₃ x y z ?_
  exact form_add_left M

theorem pairing_smul (M : Fin r → Fin r → K) (hM : Symmetric M)
    (t : K) (x y : Space M) :
    pairing M hM (smul M t x) y = t * pairing M hM x y := by
  refine Quotient.inductionOn₂ x y ?_
  exact form_scale_left M t

theorem pairing_zero (M : Fin r → Fin r → K) (hM : Symmetric M)
    (x : Space M) : pairing M hM (zeroPoint M) x = 0 := by
  refine Quotient.inductionOn x ?_
  exact form_zero_left M

/-- Equality is determined by the explicit finite family of generator pairings. -/
theorem points_separated_by_basis (M : Fin r → Fin r → K) (hM : Symmetric M)
    (x y : Space M)
    (h : ∀ i, pairing M hM x (basisPoint M i) = pairing M hM y (basisPoint M i)) :
    x = y := by
  revert h
  refine Quotient.inductionOn₂ x y ?_
  intro a b hab
  apply Quotient.sound
  funext i
  have hh := hab i
  change dot (combine M a) (unitCoefficient i) =
    dot (combine M b) (unitCoefficient i) at hh
  simpa only [dot_unit_right] using hh

theorem pairing_self_nonnegative [LE K] (M : Fin r → Fin r → K)
    (hM : PositiveSemidefinite M) (x : Space M) : 0 ≤ pairing M hM.1 x x := by
  refine Quotient.inductionOn x ?_
  exact hM.2

section PartialOrder

variable [PartialOrder K] [IsOrderedRing K]

theorem pairing_self_zero_iff_of_zero_cases
    (zero_cases : ∀ x : K, x = 0 ∨ x ≠ 0)
    (square_positive : ∀ x : K, x ≠ 0 → 0 < x*x)
    (product_positive : ∀ x y : K, 0 < x → 0 < y → 0 < x*y)
    (M : Fin r → Fin r → K) (hM : PositiveSemidefinite M) (x : Space M) :
    pairing M hM.1 x x = 0 ↔ x = zeroPoint M := by
  refine Quotient.inductionOn x ?_
  intro a
  change form M a a = 0 ↔ point M a = point M 0
  rw [point_eq_iff, combine_zero,
    quadratic_zero_iff_matrix_kernel_of_zero_cases zero_cases
      square_positive product_positive M hM]

theorem point_difference_zero_iff_of_zero_cases
    (zero_cases : ∀ x : K, x = 0 ∨ x ≠ 0)
    (square_positive : ∀ x : K, x ≠ 0 → 0 < x*x)
    (product_positive : ∀ x y : K, 0 < x → 0 < y → 0 < x*y)
    (M : Fin r → Fin r → K) (hM : PositiveSemidefinite M) (a b : Fin r → K) :
    form M (a-b) (a-b) = 0 ↔ point M a = point M b := by
  rw [quadratic_zero_iff_matrix_kernel_of_zero_cases zero_cases
    square_positive product_positive M hM, combine_sub, sub_eq_zero, point_eq_iff]

end PartialOrder

section Ordered

variable [LinearOrder K] [IsStrictOrderedRing K]

theorem pairing_self_zero_iff (M : Fin r → Fin r → K)
    (hM : PositiveSemidefinite M) (x : Space M) :
    pairing M hM.1 x x = 0 ↔ x = zeroPoint M := by
  refine Quotient.inductionOn x ?_
  intro a
  change form M a a = 0 ↔ point M a = point M 0
  rw [point_eq_iff, combine_zero, quadratic_zero_iff_matrix_kernel M hM]

theorem point_difference_zero_iff (M : Fin r → Fin r → K)
    (hM : PositiveSemidefinite M) (a b : Fin r → K) :
    form M (a-b) (a-b) = 0 ↔ point M a = point M b := by
  rw [quadratic_zero_iff_matrix_kernel M hM, combine_sub, sub_eq_zero, point_eq_iff]

end Ordered

end PHI1ACFree.PSDQuotient
