module

public import PHI1ACFree.CompatibleGram

@[expose] public section

/-! The concrete atom form over an ordered ring whose totality is only
propositional. No decidable comparison of arbitrary scalar values is needed.
The scalar properties below hold for the native Dedekind-cut reals. -/

namespace PHI1ACFree.TreeAtoms.Partial
open MaskAlgebra

variable {K : Type*} [CommRing K] [PartialOrder K] [IsOrderedRing K]

structure PositiveScalars (K : Type*) [CommRing K] [PartialOrder K] : Prop where
  zero_cases : ∀ x : K, x = 0 ∨ x ≠ 0
  square_positive : ∀ x : K, x ≠ 0 → 0 < x*x
  product_positive : ∀ x y : K, 0 < x → 0 < y → 0 < x*y
  one_positive : (0 : K) < 1

theorem sum_nonnegative {n : ℕ} (f : Mask n → K) (h : ∀ A, 0 ≤ f A) : 0 ≤ sum f := by
  induction n with
  | zero => exact h PUnit.unit
  | succ n ih => exact add_nonneg (ih _ (fun A => h (false, A))) (ih _ (fun A => h (true, A)))

theorem zero_terms_of_sum {n : ℕ} (f : Mask n → K)
    (h : ∀ A, 0 ≤ f A) (hz : sum f = 0) : ∀ A, f A = 0 := by
  induction n with
  | zero => intro A; cases A; exact hz
  | succ n ih =>
    have hf := sum_nonnegative (fun A => f (false, A)) (fun A => h (false, A))
    have ht := sum_nonnegative (fun A => f (true, A)) (fun A => h (true, A))
    have hf0 : sum (fun A => f (false, A)) = 0 := le_antisymm
      ((le_add_of_nonneg_right ht).trans (le_of_eq hz)) hf
    have ht0 : sum (fun A => f (true, A)) = 0 := by
      simpa only [sum, hf0, zero_add] using hz
    rintro ⟨b, A⟩
    cases b
    · exact ih _ (fun B => h (false, B)) hf0 A
    · exact ih _ (fun B => h (true, B)) ht0 A

theorem finSum_nonnegative {n : ℕ} (f : Fin n → K) (h : ∀ i, 0 ≤ f i) : 0 ≤ finSum f := by
  induction n with
  | zero => exact le_refl 0
  | succ n ih => exact add_nonneg (h 0) (ih _ (fun i => h i.succ))

theorem zero_terms_of_finSum {n : ℕ} (f : Fin n → K)
    (h : ∀ i, 0 ≤ f i) (hz : finSum f = 0) : ∀ i, f i = 0 := by
  induction n with
  | zero => intro i; exact Fin.elim0 i
  | succ n ih =>
    have ht := finSum_nonnegative (fun i => f i.succ) (fun i => h i.succ)
    have hf0 : f 0 = 0 := le_antisymm
      ((le_add_of_nonneg_right ht).trans (le_of_eq hz)) (h 0)
    have ht0 : finSum (fun i => f i.succ) = 0 := by
      simpa only [finSum, hf0, zero_add] using hz
    intro i
    exact Fin.cases hf0 (fun j => ih _ (fun k => h k.succ) ht0 j) i

theorem natCast_nonnegative (w : ℕ) : (0 : K) ≤ (w : K) := by
  induction w with
  | zero => simpa only [Nat.cast_zero] using (le_refl (0 : K))
  | succ w ih => simpa only [Nat.cast_succ] using add_nonneg ih (zero_le_one : (0 : K) ≤ 1)

theorem natCast_positive (hs : PositiveScalars K) {w : ℕ} (hw : 0 < w) :
    (0 : K) < (w : K) := by
  cases w with
  | zero => exact False.elim (Nat.lt_irrefl 0 hw)
  | succ w =>
    rw [Nat.cast_succ]
    exact lt_of_lt_of_le hs.one_positive (le_add_of_nonneg_left (natCast_nonnegative w))

theorem square_nonnegative (hs : PositiveScalars K) (x : K) : 0 ≤ x*x := by
  rcases hs.zero_cases x with hx | hx
  · rw [hx, zero_mul]
  · exact (hs.square_positive x hx).le

theorem zero_of_square (hs : PositiveScalars K) (x : K) (hz : x*x=0) : x=0 := by
  rcases hs.zero_cases x with hx | hx
  · exact hx
  · have hp := hs.square_positive x hx
    rw [hz] at hp
    exact False.elim (lt_irrefl 0 hp)

theorem zero_of_nonzero_mul (hs : PositiveScalars K) {b a : K}
    (hb : b ≠ 0) (hz : b*a=0) : a=0 := by
  rcases hs.zero_cases a with ha | ha
  · exact ha
  · have hp := hs.product_positive (b*b) (a*a)
      (hs.square_positive b hb) (hs.square_positive a ha)
    have he : (b*b)*(a*a) = (b*a)*(b*a) := by ring
    rw [he, hz, zero_mul] at hp
    exact False.elim (lt_irrefl 0 hp)

theorem atomSum_nonnegative {n : ℕ} (f : Atom n → K) (h : ∀ ω, 0 ≤ f ω) : 0 ≤ atomSum f := by
  apply finSum_nonnegative
  intro i
  exact add_nonneg (sum_nonnegative _ (fun U => h (principal i U)))
    (finSum_nonnegative _ (fun k => h (threshold i k)))

theorem zero_terms_of_atomSum {n : ℕ} (f : Atom n → K)
    (h : ∀ ω, 0 ≤ f ω) (hz : atomSum f = 0) : ∀ ω, f ω = 0 := by
  have hr := zero_terms_of_finSum
    (fun i => sum (fun U => f (principal i U)) + finSum (fun k => f (threshold i k)))
    (fun i => add_nonneg (sum_nonnegative _ (fun U => h (principal i U)))
      (finSum_nonnegative _ (fun k => h (threshold i k)))) hz
  rintro ⟨i, U | k⟩
  · have ht := finSum_nonnegative _ (fun k => h (threshold i k))
    have hs := sum_nonnegative _ (fun U => h (principal i U))
    have hs0 : sum (fun U => f (principal i U)) = 0 := le_antisymm
      ((le_add_of_nonneg_right ht).trans (le_of_eq (hr i))) hs
    exact zero_terms_of_sum _ (fun U => h (principal i U)) hs0 U
  · have ht := finSum_nonnegative _ (fun k => h (threshold i k))
    have hs := sum_nonnegative _ (fun U => h (principal i U))
    have ht0 : finSum (fun k => f (threshold i k)) = 0 := le_antisymm
      ((le_add_of_nonneg_left hs).trans (le_of_eq (hr i))) ht
    exact zero_terms_of_finSum _ (fun k => h (threshold i k)) ht0 k

theorem energy_nonnegative (hs : PositiveScalars K) {n : ℕ} (a : Mask n → K) :
    0 ≤ energy a :=
  atomSum_nonnegative _ (fun ω => mul_nonneg (natCast_nonnegative (weight ω))
    (square_nonnegative hs (linearValue a ω)))

theorem linearValue_zero_of_energy_zero_one (hs : PositiveScalars K) {n : ℕ}
    (a : Mask n → K) (hz : energy a = 0) (ω : Atom n) (hw : weight ω = 1) :
    linearValue a ω = 0 := by
  have ht := zero_terms_of_atomSum _
    (fun ω => mul_nonneg (natCast_nonnegative (weight ω))
      (square_nonnegative hs (linearValue a ω))) hz ω
  rw [hw, Nat.cast_one, one_mul] at ht
  exact zero_of_square hs _ ht

theorem zero_of_energy_zero (hs : PositiveScalars K) {n : ℕ} (hn : 2 ≤ n)
    (a : Mask n → K) (ha : ProperSupport a) (hz : energy a = 0) : a = 0 := by
  let i : Fin n := ⟨0, by omega⟩
  have hm : mass a = 0 := by
    have hzero := linearValue_zero_of_energy_zero_one hs a hz
      (principal i (erase (full n) i)) (full_principal_weight_one hn i)
    rw [linearValue_eq, acceptedSum_full a ha i, mul_zero, zero_sub] at hzero
    exact neg_eq_zero.mp hzero
  have hN : (0 : K) < (n.choose 2 : K) := natCast_positive hs (Nat.choose_pos hn)
  apply funext
  apply zero_of_conditional_zeta
  intro B
  by_cases hB : Proper B
  · right
    obtain ⟨j, hj⟩ := exists_bit_of_card_pos B (by have := hB.1; omega)
    have hzero := linearValue_zero_of_energy_zero_one hs a hz (principal j (erase B j))
      (principal_weight_one B j hj hB.1)
    rw [linearValue_eq, acceptedSum_principal a B j hj, hm, sub_zero] at hzero
    exact zero_of_nonzero_mul hs hN.ne' hzero
  · exact Or.inl (ha B hB)

theorem energy_positive (hs : PositiveScalars K) {n : ℕ} (hn : 2 ≤ n)
    (a : Mask n → K) (ha : ProperSupport a) (hne : a ≠ 0) : 0 < energy a := by
  apply lt_of_le_of_ne (energy_nonnegative hs a)
  intro he
  exact hne (zero_of_energy_zero hs hn a ha he.symm)

theorem gram_positive (hs : PositiveScalars K) {n : ℕ} (hn : 2 ≤ n)
    (a : Mask n → K) (ha : ProperSupport a) (hne : a ≠ 0) :
    0 < quadratic gram a := by
  rw [quadratic_gram_eq_energy]
  exact energy_positive hs hn a ha hne

end PHI1ACFree.TreeAtoms.Partial
