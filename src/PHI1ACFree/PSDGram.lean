module

public import PHI1Equivariance.PermutationRepresentation

@[expose] public section

/-! # A positive-semidefinite Gram matrix without a supplied coordinate factor

All finite sums are recursive. The matrix acts on coefficient vectors, and
its radical quotient carries the prescribed positive-definite pairing.
Neither a representative, a basis, nor a square root is selected.
-/

namespace PHI1ACFree.PSDGram

open PHI1Choice.FiniteGram
open PHI1Equivariance.PermutationRepresentation

variable {K : Type*} [CommRing K]
variable {r : ℕ}

def Symmetric (M : Fin r → Fin r → K) : Prop := ∀ i j, M i j = M j i

def form (M : Fin r → Fin r → K) (a b : Fin r → K) : K :=
  dot (combine M a) b

def scale (t : K) (a : Fin r → K) : Fin r → K := fun i => t * a i

theorem combine_apply {d : ℕ} (v : Fin r → Fin d → K)
    (a : Fin r → K) (j : Fin d) :
    combine v a j = dot a (fun i => v i j) := by
  induction r with
  | zero => rfl
  | succ r ih =>
    change a 0 * v 0 j + _ = a 0 * v 0 j + _
    rw [ih]

theorem dot_unit_left (a : Fin r → K) (i : Fin r) :
    dot (unitCoefficient i) a = a i := by
  let v : Fin r → Fin 1 → K := fun j _ => a j
  have h := congrFun (combine_unit v i) (0 : Fin 1)
  rw [combine_apply] at h
  exact h

theorem dot_unit_right (a : Fin r → K) (i : Fin r) :
    dot a (unitCoefficient i) = a i := by
  rw [dot_comm, dot_unit_left]

theorem form_nested (M : Fin r → Fin r → K) (a b : Fin r → K) :
    form M a b = dot a (fun i => dot (M i) b) := dot_combine_left M a b

theorem form_symmetric (M : Fin r → Fin r → K) (hM : Symmetric M)
    (a b : Fin r → K) : form M a b = form M b a := by
  unfold form
  rw [dot_comm (combine M a) b, dot_combine_left]
  apply congrArg (dot b)
  funext j
  rw [combine_apply, dot_comm]
  apply congrArg (fun v => dot v a)
  funext i
  exact hM i j

theorem form_unit (M : Fin r → Fin r → K) (i j : Fin r) :
    form M (unitCoefficient i) (unitCoefficient j) = M i j := by
  unfold form
  rw [combine_unit, dot_unit_right]

theorem form_zero_left (M : Fin r → Fin r → K) (b : Fin r → K) :
    form M 0 b = 0 := by
  rw [form_nested, dot_zero_left]

theorem form_add_left (M : Fin r → Fin r → K) (a b c : Fin r → K) :
    form M (a+b) c = form M a c + form M b c := by
  rw [form_nested, form_nested, form_nested, dot_add_left]

theorem form_scale_left (M : Fin r → Fin r → K) (t : K) (a b : Fin r → K) :
    form M (scale t a) b = t * form M a b := by
  rw [form_nested, form_nested]
  exact dot_scale_left t a _

theorem form_sub_left (M : Fin r → Fin r → K) (a b c : Fin r → K) :
    form M (a-b) c = form M a c - form M b c := by
  have h : a-b = a + scale (-1) b := by
    funext i
    simp only [Pi.sub_apply, Pi.add_apply, scale, neg_one_mul]
    exact sub_eq_add_neg _ _
  rw [h, form_add_left, form_scale_left]
  ring

theorem form_add_right (M : Fin r → Fin r → K) (hM : Symmetric M)
    (a b c : Fin r → K) :
    form M a (b+c) = form M a b + form M a c := by
  rw [form_symmetric M hM a (b+c), form_add_left,
    form_symmetric M hM b a, form_symmetric M hM c a]

theorem form_sub_right (M : Fin r → Fin r → K) (hM : Symmetric M)
    (a b c : Fin r → K) :
    form M a (b-c) = form M a b - form M a c := by
  rw [form_symmetric M hM a (b-c), form_sub_left,
    form_symmetric M hM b a, form_symmetric M hM c a]

theorem form_scale_right (M : Fin r → Fin r → K) (hM : Symmetric M)
    (t : K) (a b : Fin r → K) : form M a (scale t b) = t * form M a b := by
  rw [form_symmetric M hM a (scale t b), form_scale_left,
    form_symmetric M hM b a]

theorem quadratic_scale (M : Fin r → Fin r → K) (hM : Symmetric M)
    (t : K) (a : Fin r → K) :
    form M (scale t a) (scale t a) = t*t*form M a a := by
  rw [form_scale_left, form_scale_right M hM]
  ring

theorem quadratic_sub_scale (M : Fin r → Fin r → K) (hM : Symmetric M)
    (a b : Fin r → K) (t : K) :
    form M (a-scale t b) (a-scale t b) =
      form M a a - 2*t*form M a b + t*t*form M b b := by
  rw [form_sub_left, form_sub_right M hM, form_sub_right M hM,
    form_scale_left, form_scale_right M hM, form_scale_left,
    form_scale_right M hM, form_symmetric M hM b a]
  ring

/-- Positivity is a property of the supplied order; it supplies no comparison
procedure and no coordinate factorization. -/
def PositiveSemidefinite [LE K] (M : Fin r → Fin r → K) : Prop :=
  Symmetric M ∧ ∀ a, 0 ≤ form M a a

section PartialOrder

variable [PartialOrder K] [IsOrderedRing K]

/-- The radical calculation only needs propositional zero tests and strict
positivity of squares and products. In particular, no `LinearOrder` or
decidable comparison of arbitrary real numbers occurs in this interface. -/
theorem form_eq_zero_of_quadratic_zero_of_zero_cases
    (zero_cases : ∀ x : K, x = 0 ∨ x ≠ 0)
    (square_positive : ∀ x : K, x ≠ 0 → 0 < x*x)
    (product_positive : ∀ x y : K, 0 < x → 0 < y → 0 < x*y)
    (M : Fin r → Fin r → K) (hM : PositiveSemidefinite M)
    (a b : Fin r → K) (ha : form M a a = 0) : form M a b = 0 := by
  rcases zero_cases (form M a b) with hc | hc
  · exact hc
  · have hcpos := square_positive (form M a b) hc
    rcases zero_cases (form M b b) with hb | hb
    · have hn := hM.2 (a-scale (form M a b) b)
      have he : form M (a-scale (form M a b) b) (a-scale (form M a b) b) =
          -(form M a b * form M a b + form M a b * form M a b) := by
        rw [quadratic_sub_scale M hM.1, ha, hb]
        ring
      rw [he] at hn
      exact False.elim ((not_lt_of_ge (neg_nonneg.mp hn)) (add_pos hcpos hcpos))
    · have hbpos : 0 < form M b b := lt_of_le_of_ne (hM.2 b) (Ne.symm hb)
      have hn := hM.2 (scale (form M b b) a-scale (form M a b) b)
      have he : form M (scale (form M b b) a-scale (form M a b) b)
          (scale (form M b b) a-scale (form M a b) b) =
          -(form M b b * (form M a b * form M a b)) := by
        rw [quadratic_sub_scale M hM.1, quadratic_scale M hM.1, ha, form_scale_left]
        ring
      rw [he] at hn
      exact False.elim ((not_lt_of_ge (neg_nonneg.mp hn))
        (product_positive _ _ hbpos hcpos))

theorem quadratic_zero_iff_matrix_kernel_of_zero_cases
    (zero_cases : ∀ x : K, x = 0 ∨ x ≠ 0)
    (square_positive : ∀ x : K, x ≠ 0 → 0 < x*x)
    (product_positive : ∀ x y : K, 0 < x → 0 < y → 0 < x*y)
    (M : Fin r → Fin r → K) (hM : PositiveSemidefinite M) (a : Fin r → K) :
    form M a a = 0 ↔ combine M a = 0 := by
  constructor
  · intro ha
    funext i
    have h := form_eq_zero_of_quadratic_zero_of_zero_cases zero_cases
      square_positive product_positive M hM a (unitCoefficient i) ha
    change dot (combine M a) (unitCoefficient i) = 0 at h
    rw [dot_unit_right] at h
    exact h
  · intro ha
    unfold form
    rw [ha, dot_zero_left]

end PartialOrder

section Ordered

variable [LinearOrder K] [IsStrictOrderedRing K]

private theorem explicitOrderedRing : IsOrderedRing K where
  toIsOrderedAddMonoid :=
    (inferInstance : IsStrictOrderedRing K).toIsOrderedCancelAddMonoid.toIsOrderedAddMonoid
  toZeroLEOneClass := (inferInstance : IsStrictOrderedRing K).toZeroLEOneClass
  mul_le_mul_of_nonneg_left a ha b c hbc := by
    by_cases ha' : a = 0
    · rw [ha', zero_mul, zero_mul]
    · have hapos : 0 < a := lt_of_le_of_ne ha (Ne.symm ha')
      by_cases hbc' : b = c
      · rw [hbc']
      · exact (mul_lt_mul_of_pos_left (lt_of_le_of_ne hbc hbc') hapos).le
  mul_le_mul_of_nonneg_right a ha b c hbc := by
    by_cases ha' : a = 0
    · rw [ha', mul_zero, mul_zero]
    · have hapos : 0 < a := lt_of_le_of_ne ha (Ne.symm ha')
      by_cases hbc' : b = c
      · rw [hbc']
      · exact (mul_lt_mul_of_pos_right (lt_of_le_of_ne hbc hbc') hapos).le

local instance : IsOrderedRing K := explicitOrderedRing

private theorem square_pos_of_ne_zero (a : K) (ha : a ≠ 0) : 0 < a*a := by
  rcases lt_trichotomy a 0 with hn | hz | hp
  · have hneg_le : 0 ≤ -a := by
      have hh := IsOrderedAddMonoid.add_le_add_left a 0 hn.le (-a)
      simpa only [add_neg_cancel, zero_add] using hh
    have hneg : 0 < -a := lt_of_le_of_ne hneg_le
      (Ne.symm (neg_ne_zero.mpr (ne_of_lt hn)))
    simpa only [neg_mul_neg] using (mul_pos hneg hneg)
  · exact False.elim (ha hz)
  · exact mul_pos hp hp

/-- Vanishing quadratic norm lies in the bilinear radical. The proof uses
only explicit polynomial combinations, including when the second norm is zero. -/
theorem form_eq_zero_of_quadratic_zero (M : Fin r → Fin r → K)
    (hM : PositiveSemidefinite M) (a b : Fin r → K)
    (ha : form M a a = 0) : form M a b = 0 := by
  by_cases hc : form M a b = 0
  · exact hc
  · have hcpos := square_pos_of_ne_zero (form M a b) hc
    by_cases hb : form M b b = 0
    · have hn := hM.2 (a-scale (form M a b) b)
      have he : form M (a-scale (form M a b) b) (a-scale (form M a b) b) =
          -(form M a b * form M a b + form M a b * form M a b) := by
        rw [quadratic_sub_scale M hM.1, ha, hb]
        ring
      rw [he] at hn
      exact False.elim ((not_lt_of_ge (neg_nonneg.mp hn)) (add_pos hcpos hcpos))
    · have hbpos : 0 < form M b b := lt_of_le_of_ne (hM.2 b) (Ne.symm hb)
      have hn := hM.2 (scale (form M b b) a-scale (form M a b) b)
      have he : form M (scale (form M b b) a-scale (form M a b) b)
          (scale (form M b b) a-scale (form M a b) b) =
          -(form M b b * (form M a b * form M a b)) := by
        rw [quadratic_sub_scale M hM.1, quadratic_scale M hM.1, ha, form_scale_left]
        ring
      rw [he] at hn
      exact False.elim ((not_lt_of_ge (neg_nonneg.mp hn)) (mul_pos hbpos hcpos))

theorem quadratic_zero_iff_matrix_kernel (M : Fin r → Fin r → K)
    (hM : PositiveSemidefinite M) (a : Fin r → K) :
    form M a a = 0 ↔ combine M a = 0 := by
  constructor
  · intro ha
    funext i
    have h := form_eq_zero_of_quadratic_zero M hM a (unitCoefficient i) ha
    change dot (combine M a) (unitCoefficient i) = 0 at h
    rw [dot_unit_right] at h
    exact h
  · intro ha
    unfold form
    rw [ha, dot_zero_left]

end Ordered

end PHI1ACFree.PSDGram
