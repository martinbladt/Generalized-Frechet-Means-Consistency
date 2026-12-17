module

public import Mathlib.Algebra.Order.Ring.Defs
public import Mathlib.Algebra.Order.Ring.Basic
public import Mathlib.Data.Fin.Basic
public import Mathlib.Tactic.Ring

@[expose] public section

/-! # Choice-free finite-coordinate Gram rigidity

The family size and both target dimensions are arbitrary natural numbers.
All sums are explicit recursion on finite coordinates. In particular, no basis,
square root, inverse, finite-set enumeration, or representative is selected.
-/

namespace PHI1Choice.FiniteGram

variable {K : Type*} [CommRing K]

/-- The ordinary finite coordinate dot product, defined by its recursion. -/
def dot : {d : ℕ} → (Fin d → K) → (Fin d → K) → K
  | 0, _, _ => 0
  | d+1, u, v => u 0 * v 0 + dot (fun i : Fin d => u i.succ) (fun i => v i.succ)

/-- An explicit finite linear combination of an indexed vector family. -/
def combine : {r d : ℕ} → (Fin r → Fin d → K) → (Fin r → K) → Fin d → K
  | 0, _, _, _, _ => 0
  | r+1, _, v, a, k => a 0 * v 0 k + combine (fun i : Fin r => v i.succ)
      (fun i => a i.succ) k

/-- The Gram matrix of an explicit finite coordinate family. -/
def gram {r d : ℕ} (v : Fin r → Fin d → K) (i j : Fin r) : K := dot (v i) (v j)

theorem dot_comm {d : ℕ} (u v : Fin d → K) : dot u v = dot v u := by
  induction d with
  | zero => rfl
  | succ d ih =>
    simp only [dot]
    rw [ih]
    ring

theorem dot_zero_left {d : ℕ} (u : Fin d → K) : dot 0 u = 0 := by
  induction d with
  | zero => rfl
  | succ d ih =>
    simp only [dot, Pi.zero_apply, zero_mul, zero_add]
    have hz : (fun _ : Fin d => (0 : K)) = 0 := by
      funext i
      simp only [Pi.zero_apply]
    rw [hz]
    exact ih (fun i => u i.succ)

theorem dot_add_left {d : ℕ} (u v w : Fin d → K) :
    dot (u+v) w = dot u w + dot v w := by
  induction d with
  | zero => simp only [dot, add_zero]
  | succ d ih =>
    simp only [dot, Pi.add_apply]
    have htail : (fun i : Fin d => u i.succ + v i.succ) =
        (fun i : Fin d => u i.succ) + (fun i => v i.succ) := by
      funext i
      simp only [Pi.add_apply]
    rw [htail]
    rw [ih (fun i => u i.succ) (fun i => v i.succ) (fun i => w i.succ)]
    ring

theorem dot_scale_left {d : ℕ} (a : K) (u v : Fin d → K) :
    dot (fun k => a * u k) v = a * dot u v := by
  induction d with
  | zero => simp only [dot, mul_zero]
  | succ d ih =>
    simp only [dot]
    rw [ih]
    ring

theorem dot_combine_left {r d : ℕ} (v : Fin r → Fin d → K)
    (a : Fin r → K) (u : Fin d → K) :
    dot (combine v a) u = dot a (fun i => dot (v i) u) := by
  induction r with
  | zero => exact dot_zero_left u
  | succ r ih =>
    change dot ((fun k => a 0 * v 0 k) +
      combine (fun i : Fin r => v i.succ) (fun i => a i.succ)) u = _
    rw [dot_add_left, dot_scale_left, ih]
    rfl

theorem dot_combine_right {r d : ℕ} (v : Fin r → Fin d → K)
    (a : Fin r → K) (u : Fin d → K) :
    dot u (combine v a) = dot a (fun i => dot u (v i)) := by
  rw [dot_comm u, dot_combine_left]
  apply congrArg (dot a)
  funext i
  exact dot_comm _ _

theorem dot_combine_both {r s d : ℕ} (v : Fin r → Fin d → K)
    (w : Fin s → Fin d → K) (a : Fin r → K) (b : Fin s → K) :
    dot (combine v a) (combine w b) =
      dot a (fun i => dot b (fun j => dot (v i) (w j))) := by
  rw [dot_combine_left]
  apply congrArg (dot a)
  funext i
  exact dot_combine_right _ _ _

/-- An explicit Gram certificate preserves all bilinear combinations, even
when the two target coordinate spaces have different dimensions. -/
theorem gram_preserves_combinations {r d e : ℕ}
    (v : Fin r → Fin d → K) (w : Fin r → Fin e → K)
    (h : ∀ i j, gram v i j = gram w i j) (a b : Fin r → K) :
    dot (combine v a) (combine v b) = dot (combine w a) (combine w b) := by
  rw [dot_combine_both, dot_combine_both]
  apply congrArg (dot a)
  funext i
  apply congrArg (dot b)
  funext j
  exact h i j

theorem combine_sub {r d : ℕ} (v : Fin r → Fin d → K) (a b : Fin r → K) :
    combine v (a-b) = combine v a - combine v b := by
  induction r with
  | zero => funext k; simp only [combine, Pi.sub_apply, sub_self]
  | succ r ih =>
    funext k
    change (a 0-b 0)*v 0 k +
      combine (fun i : Fin r => v i.succ)
        ((fun i => a i.succ) - (fun i => b i.succ)) k = _
    rw [ih]
    simp only [combine, Pi.sub_apply]
    ring

theorem dot_sub_self {d : ℕ} (u v : Fin d → K) :
    dot (u-v) (u-v) = dot u u - dot u v - dot v u + dot v v := by
  induction d with
  | zero => simp only [dot, sub_self, add_zero]
  | succ d ih =>
    simp only [dot, Pi.sub_apply]
    have htail : (fun i : Fin d => u i.succ - v i.succ) =
        (fun i : Fin d => u i.succ) - (fun i => v i.succ) := by
      funext i
      simp only [Pi.sub_apply]
    rw [htail]
    rw [ih (fun i => u i.succ) (fun i => v i.succ)]
    ring

section Ordered
variable [LinearOrder K] [IsStrictOrderedRing K]

/- The library conversion from strict to weak ordered-ring structure currently
uses choice transitively. Construct its finite order cases directly instead. -/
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

theorem dot_self_nonneg {d : ℕ} (u : Fin d → K) : 0 ≤ dot u u := by
  induction d with
  | zero => exact le_refl 0
  | succ d ih => exact add_nonneg (mul_self_nonneg _) (ih _)

private theorem zero_of_square_nonpos (a : K) (h : a*a ≤ 0) : a = 0 := by
  rcases lt_trichotomy a 0 with hn | hz | hp
  · have hneg_le : 0 ≤ -a := by
      have hh := IsOrderedAddMonoid.add_le_add_left a 0 hn.le (-a)
      simpa only [add_neg_cancel, zero_add] using hh
    have hneg : 0 < -a := lt_of_le_of_ne hneg_le
      (Ne.symm (neg_ne_zero.mpr (ne_of_lt hn)))
    have hsq : 0 < a*a := by
      simpa only [neg_mul_neg] using (mul_pos hneg hneg)
    exact False.elim ((not_lt_of_ge h) hsq)
  · exact hz
  · exact False.elim ((not_lt_of_ge h) (mul_pos hp hp))

/-- Positive definiteness is proved by explicit induction on the target dimension. -/
theorem dot_self_eq_zero_iff {d : ℕ} (u : Fin d → K) : dot u u = 0 ↔ u = 0 := by
  constructor
  · intro h
    induction d with
    | zero => funext i; exact Fin.elim0 i
    | succ d ih =>
      let t : Fin d → K := fun i => u i.succ
      have ht : 0 ≤ dot t t := dot_self_nonneg t
      change u 0 * u 0 + dot t t = 0 at h
      have hsq : u 0 * u 0 ≤ 0 := by
        calc
          u 0 * u 0 ≤ u 0 * u 0 + dot t t := le_add_of_nonneg_right ht
          _ = 0 := h
      have h0 : u 0 = 0 := zero_of_square_nonpos _ hsq
      have htt : dot t t = 0 := by simpa only [h0, zero_mul, zero_add] using h
      have htail : t = 0 := ih t htt
      funext i
      refine Fin.cases h0 (fun j => ?_) i
      exact congrFun htail j
  · rintro rfl
    exact dot_zero_left 0

/-- Equal finite Gram matrices give exactly the same linear relations. -/
theorem gram_kernel_iff {r d e : ℕ}
    (v : Fin r → Fin d → K) (w : Fin r → Fin e → K)
    (h : ∀ i j, gram v i j = gram w i j) (a : Fin r → K) :
    combine v a = 0 ↔ combine w a = 0 := by
  rw [← dot_self_eq_zero_iff, ← dot_self_eq_zero_iff]
  rw [gram_preserves_combinations v w h a a]

/-- Consequently the correspondence on represented vectors is well defined in
both directions; it does not depend on a chosen representation. -/
theorem gram_equal_combinations_iff {r d e : ℕ}
    (v : Fin r → Fin d → K) (w : Fin r → Fin e → K)
    (h : ∀ i j, gram v i j = gram w i j) (a b : Fin r → K) :
    combine v a = combine v b ↔ combine w a = combine w b := by
  have hh := gram_kernel_iff v w h (a-b)
  simpa only [combine_sub, sub_eq_zero] using hh

/-- An explicit spanning family determines a vector from its Gram data and norm.
This is a general finite-dimensional replacement for choosing an orthonormal basis. -/
theorem finite_landmark_rigidity {r d : ℕ}
    (p : Fin r → Fin d → K) (a : Fin r → K) (u v : Fin d → K)
    (hnorm : dot u u = dot v v)
    (hlandmark : ∀ i, dot u (p i) = dot v (p i))
    (hspan : v = combine p a) : u = v := by
  have huv : dot u v = dot v v := by
    calc
      dot u v = dot u (combine p a) := congrArg (dot u) hspan
      _ = dot a (fun i => dot u (p i)) := dot_combine_right _ _ _
      _ = dot a (fun i => dot v (p i)) := congrArg (dot a) (funext hlandmark)
      _ = dot v (combine p a) := (dot_combine_right _ _ _).symm
      _ = dot v v := congrArg (dot v) hspan.symm
  have hvu : dot v u = dot v v := (dot_comm v u).trans huv
  have hzero : dot (u-v) (u-v) = 0 := by
    rw [dot_sub_self, hnorm, huv, hvu]
    ring
  exact sub_eq_zero.mp ((dot_self_eq_zero_iff _).mp hzero)

end Ordered
end PHI1Choice.FiniteGram
