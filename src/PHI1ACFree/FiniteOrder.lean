module

public import PHI1ACFree.MaskAlgebra

@[expose] public section

namespace PHI1ACFree.MaskAlgebra

variable {K : Type*} [CommRing K] [LinearOrder K] [IsStrictOrderedRing K]

/-- Explicit strict-to-weak order conversion, with no classical conversion. -/
theorem explicitOrderedRing : IsOrderedRing K where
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

theorem sum_nonneg {n : ℕ} (f : Mask n → K) (h : ∀ A, 0 ≤ f A) : 0 ≤ sum f := by
  induction n with
  | zero => exact h PUnit.unit
  | succ n ih => exact add_nonneg (ih _ (fun A => h (false, A))) (ih _ (fun A => h (true, A)))

theorem zero_terms_of_sum_zero {n : ℕ} (f : Mask n → K)
    (h : ∀ A, 0 ≤ f A) (hz : sum f = 0) : ∀ A, f A = 0 := by
  induction n with
  | zero => intro A; cases A; exact hz
  | succ n ih =>
    have hf := sum_nonneg (fun A => f (false, A)) (fun A => h (false, A))
    have ht := sum_nonneg (fun A => f (true, A)) (fun A => h (true, A))
    have hf0 : sum (fun A => f (false, A)) = 0 := le_antisymm
      ((le_add_of_nonneg_right ht).trans (le_of_eq hz)) hf
    have ht0 : sum (fun A => f (true, A)) = 0 := by
      simpa only [sum, hf0, zero_add] using hz
    rintro ⟨b, A⟩
    cases b
    · exact ih _ (fun B => h (false, B)) hf0 A
    · exact ih _ (fun B => h (true, B)) ht0 A

theorem finSum_nonneg {n : ℕ} (f : Fin n → K) (h : ∀ i, 0 ≤ f i) : 0 ≤ finSum f := by
  induction n with
  | zero => exact le_refl 0
  | succ n ih => exact add_nonneg (h 0) (ih _ (fun i => h i.succ))

theorem zero_terms_of_finSum_zero {n : ℕ} (f : Fin n → K)
    (h : ∀ i, 0 ≤ f i) (hz : finSum f = 0) : ∀ i, f i = 0 := by
  induction n with
  | zero => intro i; exact Fin.elim0 i
  | succ n ih =>
    have ht := finSum_nonneg (fun i => f i.succ) (fun i => h i.succ)
    have hf0 : f 0 = 0 := le_antisymm
      ((le_add_of_nonneg_right ht).trans (le_of_eq hz)) (h 0)
    have ht0 : finSum (fun i => f i.succ) = 0 := by
      simpa only [finSum, hf0, zero_add] using hz
    intro i
    exact Fin.cases hf0 (fun j => ih _ (fun k => h k.succ) ht0 j) i

theorem square_nonneg (a : K) : 0 ≤ a*a := mul_self_nonneg a

theorem zero_of_square_zero (a : K) (h : a*a = 0) : a = 0 := by
  have hz : PHI1Choice.FiniteGram.dot (fun _ : Fin 1 => a) (fun _ => a) = 0 := by
    simpa only [PHI1Choice.FiniteGram.dot, add_zero] using h
  have hf := (PHI1Choice.FiniteGram.dot_self_eq_zero_iff _).mp hz
  exact congrFun hf 0

theorem nat_cast_nonneg_explicit (w : ℕ) : (0 : K) ≤ (w : K) := by
  induction w with
  | zero => simpa only [Nat.cast_zero] using (le_refl (0 : K))
  | succ w ih => simpa only [Nat.cast_succ] using add_nonneg ih (zero_le_one : (0 : K) ≤ 1)

theorem zero_lt_one_explicit : (0 : K) < 1 := by
  have h01 : (0 : K) ≠ 1 := by
    intro h
    rcases (inferInstance : IsStrictOrderedRing K).toNontrivial.exists_pair_ne with ⟨a, b, hab⟩
    have he (x : K) : x = 0 := by
      calc
        x = 1 * x := (one_mul x).symm
        _ = 0 * x := congrArg (fun y : K => y * x) h.symm
        _ = 0 := zero_mul x
    exact hab ((he a).trans (he b).symm)
  exact lt_of_le_of_ne zero_le_one h01

theorem nat_cast_pos_explicit {w : ℕ} (hw : 0 < w) : (0 : K) < (w : K) := by
  cases w with
  | zero => exact False.elim (Nat.lt_irrefl 0 hw)
  | succ w =>
    simpa only [Nat.cast_succ] using
      add_pos_of_nonneg_of_pos (nat_cast_nonneg_explicit w) (zero_lt_one_explicit : (0 : K) < 1)

theorem zero_of_pos_mul {b a : K} (hb : 0 < b) (h : b*a = 0) : a = 0 := by
  rcases lt_trichotomy a 0 with ha | ha | ha
  · have hh := mul_lt_mul_of_pos_left ha hb
    rw [h, mul_zero] at hh
    exact False.elim ((lt_irrefl 0) hh)
  · exact ha
  · have hh := mul_pos hb ha
    rw [h] at hh
    exact False.elim ((lt_irrefl 0) hh)

theorem weighted_square_nonneg (w : ℕ) (a : K) : 0 ≤ (w : K) * (a*a) :=
  mul_nonneg (nat_cast_nonneg_explicit w) (square_nonneg a)

theorem zero_of_weighted_square_zero {w : ℕ} (hw : 0 < w) (a : K)
    (h : (w : K) * (a*a) = 0) : a = 0 :=
  zero_of_square_zero a (zero_of_pos_mul (nat_cast_pos_explicit hw) h)

end PHI1ACFree.MaskAlgebra
