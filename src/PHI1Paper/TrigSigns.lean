module

public import PHI1Paper.TrigTaylor
public import PHI1Paper.Native.ChoiceFreeCutScaleBalance

@[expose] public section

/-! # Taylor sign certificates for the first positive sine zero -/

namespace PhiMeans.ChoiceFree

open BracketedReal

local notation "Q" => ConstructiveRational
local notation "C" => CutReal
local notation "q" => (ofBase : ConstructiveRational → CutReal)

attribute [local instance 2000] BracketedReal.orderedRingOfStrictLinearOrder

private local instance (priority := 2000) : NoMaxOrder Q :=
  ⟨fun a => ⟨a + 1, lt_add_of_pos_right a ConstructiveRational.zero_lt_fraction_one⟩⟩

private local instance (priority := 2000) : IsOrderedAddMonoid Q :=
  ConstructiveRational.instIsOrderedAddMonoid

private theorem qOnePos : 0 < (1 : Q) := ConstructiveRational.zero_lt_fraction_one

private theorem q_sub (a b : Q) : q (a - b) = q a - q b := by
  rw [sub_eq_add_neg, ofBase_add, ofBase_neg, sub_eq_add_neg]

private theorem cut_mul_nonneg {a b : C} (ha : 0 ≤ a) (hb : 0 ≤ b) : 0 ≤ a * b :=
  (signedMul_eq_mulNonneg ha hb).symm ▸ mulNonneg_nonneg a b ha hb

private theorem cast_mono_q {i j : ℕ} (h : i ≤ j) : (i : Q) ≤ j := by
  have hn (k : ℕ) : (0 : Q) ≤ k := by
    induction k with
    | zero => rw [Nat.cast_zero]
    | succ k ih => rw [Nat.cast_succ]; exact add_nonneg ih qOnePos.le
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le h
  rw [Nat.cast_add]
  exact le_add_of_nonneg_right (hn k)

private theorem monomial_succ (x : C) (n : ℕ) :
    cutTaylorMonomial x (n + 1) = cutTaylorMonomial x n * x * q (natReciprocal n) := by
  simp only [cutTaylorMonomial, expTaylorTerm, mul_one, ofBase_mul, pow_succ]
  ring

private theorem monomial_nonneg {x : C} (hx : 0 ≤ x) (n : ℕ) : 0 ≤ cutTaylorMonomial x n := by
  induction n with
  | zero =>
    change 0 ≤ x ^ 0 * q 1
    rw [pow_zero, one_mul]
    exact ofBase_le_iff.mpr qOnePos.le
  | succ n ih =>
    rw [monomial_succ]
    exact cut_mul_nonneg (cut_mul_nonneg ih hx) (ofBase_le_iff.mpr (natReciprocal_pos n).le)

private theorem monomial_succ_le {x : C} (hx : 0 ≤ x) (hx₄ : x ≤ q 4) {n : ℕ} (hn : 3 ≤ n) :
    cutTaylorMonomial x (n + 1) ≤ cutTaylorMonomial x n := by
  have hr : 0 ≤ natReciprocal n := (natReciprocal_pos n).le
  have hn4 : (4 : Q) ≤ ((n + 1 : ℕ) : Q) := by
    have := cast_mono_q (Nat.succ_le_succ hn)
    exact (show (4 : Q) = ((4 : ℕ) : Q) from rfl).le.trans this
  have hbound : x * q (natReciprocal n) ≤ 1 := calc
    _ ≤ q (((n + 1 : ℕ) : Q)) * q (natReciprocal n) :=
      cut_mul_le_mul_right (hx₄.trans (ofBase_le_iff.mpr hn4)) (ofBase_le_iff.mpr hr)
    _ = _ := by rw [← ofBase_mul, mul_comm, natReciprocal_mul_cast]; rfl
  rw [monomial_succ, mul_assoc]
  exact (cut_mul_le_mul_left hbound (monomial_nonneg hx n)).trans_eq (mul_one _)

private def alternating (f : ℕ → C) (n : ℕ) : C :=
  partialSum (fun j => (-1 : C) ^ j * f j) n

private theorem cos_even_sum (x : C) (n : ℕ) :
    cutCosTaylorSum x (2 * n) = alternating (fun j => cutTaylorMonomial x (2 * j)) n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [show 2 * (n + 1) = 2 * n + 1 + 1 by omega]
    change cutCosTaylorSum x (2 * n) + (cutTrigTaylorTerm x (2 * n)).1 +
      (cutTrigTaylorTerm x (2 * n + 1)).1 =
      alternating (fun j => cutTaylorMonomial x (2 * j)) n + (-1 : C)^n * cutTaylorMonomial x (2*n)
    rw [ih, cutTrigTaylorTerm_even, cutTrigTaylorTerm_odd, _root_.add_zero]

private theorem sin_even_sum (x : C) (n : ℕ) :
    cutSinTaylorSum x (2 * n) = alternating (fun j => cutTaylorMonomial x (2 * j + 1)) n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [show 2 * (n + 1) = 2 * n + 1 + 1 by omega]
    change cutSinTaylorSum x (2 * n) + (cutTrigTaylorTerm x (2 * n)).2 +
      (cutTrigTaylorTerm x (2 * n + 1)).2 =
      alternating (fun j => cutTaylorMonomial x (2 * j + 1)) n +
        (-1 : C)^n * cutTaylorMonomial x (2*n+1)
    rw [ih, cutTrigTaylorTerm_even, cutTrigTaylorTerm_odd, _root_.add_zero]

private theorem converges_on_pair_subsequence {f : ℕ → C} {a : C}
    (h : CutConvergesTo f a) (k : ℕ) : CutConvergesTo (fun n => f (k + 2 * n)) a := by
  intro ε hε
  obtain ⟨N, hN⟩ := h ε hε
  exact ⟨N, fun n hn => hN (k + 2 * n) (by omega)⟩

private theorem le_limit_of_lower {f : ℕ → C} {a b : C} (h : CutConvergesTo f b)
    (hl : ∀ n : ℕ, a ≤ f n) : a ≤ b := by
  apply le_of_forall_le_add_ofBase
  intro ε hε
  obtain ⟨N, hN⟩ := h ε hε
  exact (hl N).trans (hN N le_rfl).1

private theorem limit_le_of_upper {f : ℕ → C} {a b : C} (h : CutConvergesTo f a)
    (hu : ∀ n : ℕ, f n ≤ b) : a ≤ b := by
  apply le_of_forall_le_add_ofBase
  intro ε hε
  obtain ⟨N, hN⟩ := h ε hε
  exact (hN N le_rfl).2.trans (_root_.add_le_add (hu N) le_rfl)

private theorem alternating_pair (f : ℕ → C) (n : ℕ) :
    alternating f (n + 2) = alternating f n + (-1 : C)^n * (f n - f (n + 1)) := by
  change alternating f n + (-1 : C)^n * f n + (-1 : C)^(n+1) * f (n+1) = _
  rw [pow_succ]
  ring

private theorem alternating_lower_four (f : ℕ → C) (h : ∀ i ≥ 4, f (i + 1) ≤ f i) (n : ℕ) :
    alternating f 4 ≤ alternating f (4 + 2 * n) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [show 4 + 2 * (n + 1) = (4 + 2 * n) + 2 by omega, alternating_pair f (4 + 2 * n)]
    have hsign : (-1 : C)^(4 + 2 * n) = 1 := by
      rw [show 4 + 2 * n = 2 * (2 + n) by omega, pow_mul,
        show (-1 : C)^2 = 1 by ring, one_pow]
    rw [hsign, one_mul]
    exact ih.trans (le_add_of_nonneg_right (sub_nonneg.mpr (h _ (by omega))))

private theorem alternating_upper_five (f : ℕ → C) (h : ∀ i ≥ 5, f (i + 1) ≤ f i) (n : ℕ) :
    alternating f (5 + 2 * n) ≤ alternating f 5 := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [show 5 + 2 * (n + 1) = (5 + 2 * n) + 2 by omega, alternating_pair f (5 + 2 * n)]
    have hsign : (-1 : C)^(5 + 2 * n) = -1 := by
      rw [show 5 + 2 * n = 2 * (2 + n) + 1 by omega, pow_succ, pow_mul,
        show (-1 : C)^2 = 1 by ring, one_pow, one_mul]
    rw [hsign]
    calc
      _ = alternating f (5 + 2 * n) - (f (5 + 2 * n) - f (5 + 2 * n + 1)) := by ring
      _ ≤ alternating f (5 + 2 * n) := sub_le_self _ (sub_nonneg.mpr (h _ (by omega)))
      _ ≤ _ := ih

private theorem family_decreasing {x : C} (hx : 0 ≤ x) (hx₄ : x ≤ q 4) (parity : ℕ)
    (i : ℕ) (hi : 3 ≤ 2 * i + parity) :
    cutTaylorMonomial x (2 * (i + 1) + parity) ≤ cutTaylorMonomial x (2 * i + parity) := by
  have h₁ := monomial_succ_le hx hx₄ hi
  have h₂ := monomial_succ_le hx hx₄ (show 3 ≤ (2 * i + parity) + 1 by omega)
  rw [show 2 * (i + 1) + parity = (2 * i + parity) + 1 + 1 by omega]
  exact h₂.trans h₁

private theorem sin_lower_four {x : C} (hx : 0 ≤ x) (hx₄ : x ≤ q 4) :
    alternating (fun j => cutTaylorMonomial x (2 * j + 1)) 4 ≤ cutSin x := by
  have hg := converges_on_pair_subsequence (cutSinTaylorSum_converges x) 8
  have hseq (n : ℕ) : cutSinTaylorSum x (8 + 2 * n) =
      alternating (fun j => cutTaylorMonomial x (2 * j + 1)) (4 + n) := by
    rw [show 8 + 2 * n = 2 * (4 + n) by omega, sin_even_sum]
  have hg' := converges_on_pair_subsequence hg 0
  apply le_limit_of_lower hg'
  intro n
  rw [hseq, Nat.zero_add]
  exact alternating_lower_four _ (fun i hi => family_decreasing hx hx₄ 1 i (by omega)) n

private theorem sin_upper_five {x : C} (hx : 0 ≤ x) (hx₄ : x ≤ q 4) :
    cutSin x ≤ alternating (fun j => cutTaylorMonomial x (2 * j + 1)) 5 := by
  have hg := converges_on_pair_subsequence
    (converges_on_pair_subsequence (cutSinTaylorSum_converges x) 10) 0
  apply limit_le_of_upper hg
  intro n
  rw [show 10 + 2 * (0 + 2 * n) = 2 * (5 + 2 * n) by omega, sin_even_sum]
  exact alternating_upper_five _ (fun i hi => family_decreasing hx hx₄ 1 i (by omega)) n

private theorem cos_upper_five {x : C} (hx : 0 ≤ x) (hx₄ : x ≤ q 4) :
    cutCos x ≤ alternating (fun j => cutTaylorMonomial x (2 * j)) 5 := by
  have hg := converges_on_pair_subsequence
    (converges_on_pair_subsequence (cutCosTaylorSum_converges x) 10) 0
  apply limit_le_of_upper hg
  intro n
  rw [show 10 + 2 * (0 + 2 * n) = 2 * (5 + 2 * n) by omega, cos_even_sum]
  exact alternating_upper_five _ (fun i hi => family_decreasing hx hx₄ 0 i (by omega)) n

/-- The rational endpoint 10/3 for the first sine-zero bracket. -/
def sineRootUpper : Q := ConstructiveRational.fraction 10 3 (by decide)

/-- The rational endpoint 91/30 of the positive-sine Taylor certificate. -/
def sinePositiveThrough : Q := ConstructiveRational.fraction 91 30 (by decide)

/-- The uniform rational bound −1/32 for cosine on the first-root bracket. -/
def cosineRootUpper : Q := ConstructiveRational.fraction (-1) 32 (by decide)

private def sineSquareUpper : Q := ConstructiveRational.fraction 37 4 (by decide)
private def cosineSquareUpper : Q := ConstructiveRational.fraction 34 3 (by decide)
private def cosineLinearBound : Q := ConstructiveRational.fraction 1 36 (by decide)
private def oneQuarter : Q := ConstructiveRational.fraction 1 4 (by decide)
private def nineCubed : Q := ConstructiveRational.fraction 729 1 (by decide)

private def rationalFactorial : ℕ → Q
  | 0 => 1
  | n + 1 => ((n + 1 : ℕ) : Q) * rationalFactorial n

private theorem rationalFactorial_eq (n : ℕ) : rationalFactorial n = (Nat.factorial n : Q) := by
  induction n with
  | zero => rfl
  | succ n ih => rw [rationalFactorial, Nat.factorial_succ, Nat.cast_mul, ih]

private def factRecip (n : ℕ) : Q := fieldInverse (rationalFactorial n)

private theorem monomial_fact (x : C) (n : ℕ) :
    cutTaylorMonomial x n = x^n * q (factRecip n) := by
  rw [cutTaylorMonomial_eq_pow_fact, factRecip, rationalFactorial_eq]

private theorem q_pow (r : Q) (n : ℕ) : q (r ^ n) = q r ^ n := by
  induction n with
  | zero => rfl
  | succ n ih => rw [pow_succ, pow_succ, ofBase_mul, ih]

private def sinLowerPolynomial (y : C) : C :=
  1 - y * q (factRecip 3) + y^2 * q (factRecip 5) - y^3 * q (factRecip 7)

private theorem sin_lower_four_eq (x : C) :
    alternating (fun j => cutTaylorMonomial x (2 * j + 1)) 4 =
      x * sinLowerPolynomial (x * x) := by
  unfold alternating sinLowerPolynomial
  simp only [partialSum, monomial_fact, pow_zero, pow_one, one_mul, _root_.zero_add]
  rw [show factRecip (2 * 0 + 1) = 1 from by decide, show (q (1 : Q) : C) = 1 from rfl]
  ring

private theorem sin_upper_five_eq (x : C) :
    alternating (fun j => cutTaylorMonomial x (2 * j + 1)) 5 =
      x * sinLowerPolynomial (x * x) + x^9 * q (factRecip 9) := by
  change alternating (fun j => cutTaylorMonomial x (2 * j + 1)) 4 +
    (-1 : C)^4 * cutTaylorMonomial x (2 * 4 + 1) = _
  rw [sin_lower_four_eq, monomial_fact, show (-1 : C)^4 = 1 by ring, one_mul]

private theorem cos_upper_five_eq (x : C) :
    alternating (fun j => cutTaylorMonomial x (2 * j)) 5 =
      1 - (x*x) * (q (factRecip 2) - (x*x) * q (factRecip 4)) -
        (x*x)^3 * (q (factRecip 6) - (x*x) * q (factRecip 8)) := by
  unfold alternating
  simp only [partialSum, monomial_fact, pow_zero, pow_one, one_mul, _root_.zero_add]
  rw [show factRecip (2 * 0) = 1 from by decide, show (q (1 : Q) : C) = 1 from rfl]
  ring

/-- Sine is witnessed positive up to 91/30, which overlaps the root bracket
starting at 3. -/
theorem cutSin_positive_le_pi_left_overlap {x : CutReal} (hx : HasPositiveLowerBound x)
    (hxmax : x ≤ q sinePositiveThrough) : HasPositiveLowerBound (cutSin x) := by
  have hx₄ := hxmax.trans (ofBase_le_iff.mpr (by decide : sinePositiveThrough ≤ 4))
  let y := x * x
  let Y : C := q sineSquareUpper
  have hy : 0 ≤ y := cut_mul_nonneg hx.nonneg hx.nonneg
  have hY : 0 ≤ Y := ofBase_le_iff.mpr (by decide : (0 : Q) ≤ sineSquareUpper)
  have hyY : y ≤ Y := calc
    _ ≤ q sinePositiveThrough * q sinePositiveThrough := mul_le_mul_of_nonnegative hx.nonneg hx.nonneg hxmax hxmax
    _ ≤ _ := by rw [← ofBase_mul]; exact ofBase_le_iff.mpr (by decide)
  have hB : 0 ≤ q (factRecip 5) := ofBase_le_iff.mpr (by decide)
  have hD : 0 ≤ q (factRecip 7) := ofBase_le_iff.mpr (by decide)
  have hAB : (Y + y) * q (factRecip 5) ≤ q (factRecip 3) := calc
    _ ≤ (Y + Y) * q (factRecip 5) := cut_mul_le_mul_right (_root_.add_le_add le_rfl hyY) hB
    _ ≤ _ := by
      unfold Y
      rw [← ofBase_add, ← ofBase_mul]
      exact ofBase_le_iff.mpr (by decide)
  have hfac : 0 ≤ q (factRecip 3) - (Y + y) * q (factRecip 5) +
      (Y^2 + Y*y + y^2) * q (factRecip 7) := by
    apply _root_.add_nonneg (sub_nonneg.mpr hAB)
    apply cut_mul_nonneg _ hD
    rw [pow_two, pow_two]
    exact _root_.add_nonneg (_root_.add_nonneg (cut_mul_nonneg hY hY) (cut_mul_nonneg hY hy))
      (cut_mul_nonneg hy hy)
  have hpoly : sinLowerPolynomial Y ≤ sinLowerPolynomial y := by
    apply sub_nonneg.mp
    calc
      0 ≤ (Y-y) * (q (factRecip 3) - (Y+y) * q (factRecip 5) +
          (Y^2 + Y*y + y^2) * q (factRecip 7)) := cut_mul_nonneg (sub_nonneg.mpr hyY) hfac
      _ = _ := by unfold sinLowerPolynomial; ring
  have hpos : HasPositiveLowerBound (sinLowerPolynomial Y) := by
    unfold sinLowerPolynomial Y
    rw [← q_pow, ← q_pow, ← ofBase_mul, ← ofBase_mul, ← ofBase_mul,
      show (1 : C) = q 1 from rfl, ← q_sub, ← ofBase_add, ← q_sub]
    exact ofBase_hasPositiveLowerBound (by decide)
  have hlo := sin_lower_four hx.nonneg hx₄
  rw [sin_lower_four_eq] at hlo
  exact (hasPositiveLowerBound_mul hx (hpos.mono hpoly)).mono hlo

/-- The upper end of the first-root bracket has witnessed negative sine. -/
theorem cutSin_tenThirds_negative :
    HasPositiveLowerBound (-cutSin (q sineRootUpper)) := by
  let b : Q := sineRootUpper
  have hu := sin_upper_five (x := q b) (ofBase_le_iff.mpr (by decide)) (ofBase_le_iff.mpr (by decide))
  rw [sin_upper_five_eq] at hu
  have hneg := neg_le_neg hu
  unfold sinLowerPolynomial at hneg
  rw [← ofBase_mul, ← q_pow, ← q_pow, ← q_pow, ← ofBase_mul, ← ofBase_mul, ← ofBase_mul,
    show (1 : C) = q 1 from rfl, ← q_sub, ← ofBase_add, ← q_sub, ← ofBase_mul,
    ← ofBase_mul, ← ofBase_add, ← ofBase_neg] at hneg
  exact (ofBase_hasPositiveLowerBound (by decide)).mono hneg

/-- Cosine has a uniform negative bound on the first-root bracket. -/
theorem cutCos_le_neg_on_piBracket {x : C} (hlo : q 3 ≤ x) (hhi : x ≤ q sineRootUpper) :
    cutCos x ≤ q cosineRootUpper := by
  have hx₀ : 0 ≤ x := (ofBase_le_iff.mpr (by decide : (0 : Q) ≤ 3)).trans hlo
  have hx₄ := hhi.trans (ofBase_le_iff.mpr (by decide : sineRootUpper ≤ 4))
  let y := x * x
  have hy₀ : 0 ≤ y := cut_mul_nonneg hx₀ hx₀
  have hy₉ : q 9 ≤ y := calc
    _ = q 3 * q 3 := by rw [← ofBase_mul]; exact congrArg q (by decide)
    _ ≤ _ := mul_le_mul_of_nonnegative (ofBase_le_iff.mpr (by decide : (0 : Q) ≤ 3))
      (ofBase_le_iff.mpr (by decide : (0 : Q) ≤ 3)) hlo hlo
  have hyHigh : y ≤ q cosineSquareUpper := calc
    _ ≤ q sineRootUpper * q sineRootUpper := mul_le_mul_of_nonnegative hx₀ hx₀ hhi hhi
    _ ≤ _ := by rw [← ofBase_mul]; exact ofBase_le_iff.mpr (by decide)
  have hy12 := hyHigh.trans (ofBase_le_iff.mpr (by decide : cosineSquareUpper ≤ 12))
  let k := factRecip 6 - 12 * factRecip 8
  have hfirst : q cosineLinearBound ≤ q (factRecip 2) - y * q (factRecip 4) := calc
    _ = q (factRecip 2) - q cosineSquareUpper * q (factRecip 4) := by
      rw [← ofBase_mul, ← q_sub]
      exact congrArg q (by decide)
    _ ≤ _ := sub_le_sub_left (cut_mul_le_mul_right hyHigh (ofBase_le_iff.mpr (by decide))) _
  have hsecond : q k ≤ q (factRecip 6) - y * q (factRecip 8) := calc
    _ = q (factRecip 6) - q 12 * q (factRecip 8) := by
      unfold k
      rw [← ofBase_mul, ← q_sub]
    _ ≤ _ := sub_le_sub_left (cut_mul_le_mul_right hy12 (ofBase_le_iff.mpr (by decide))) _
  have hfirstprod : q oneQuarter ≤ y * (q (factRecip 2) - y * q (factRecip 4)) := calc
    _ = q 9 * q cosineLinearBound := by rw [← ofBase_mul]; exact congrArg q (by decide)
    _ ≤ _ := mul_le_mul_of_nonnegative (ofBase_le_iff.mpr (by decide : (0 : Q) ≤ 9))
      (ofBase_le_iff.mpr (by decide : (0 : Q) ≤ cosineLinearBound)) hy₉ hfirst
  have hpow : q nineCubed ≤ y^3 := by
    have h9p : 0 ≤ (q 9 : C) := ofBase_le_iff.mpr (by decide)
    have h81 : q 9 * q 9 ≤ y*y := mul_le_mul_of_nonnegative h9p h9p hy₉ hy₉
    calc
      _ = (q 9 * q 9) * q 9 := by rw [← ofBase_mul, ← ofBase_mul]; exact congrArg q (by decide)
      _ ≤ y*y*y := mul_le_mul_of_nonnegative (cut_mul_nonneg h9p h9p) h9p h81 hy₉
      _ = _ := by ring
  have hsecondprod : q (nineCubed * k) ≤ y^3 * (q (factRecip 6) - y * q (factRecip 8)) := by
    rw [ofBase_mul]
    exact mul_le_mul_of_nonnegative (ofBase_le_iff.mpr (by decide))
      (ofBase_le_iff.mpr (by decide)) hpow hsecond
  have hbase := cos_upper_five hx₀ hx₄
  rw [cos_upper_five_eq] at hbase
  calc
    _ ≤ 1 - y * (q (factRecip 2) - y * q (factRecip 4)) -
        y^3 * (q (factRecip 6) - y * q (factRecip 8)) := hbase
    _ ≤ 1 - q oneQuarter - q (nineCubed * k) := sub_le_sub (sub_le_sub_left hfirstprod 1) hsecondprod
    _ ≤ _ := by
      rw [show (1 : C) = q 1 from rfl, ← q_sub, ← q_sub]
      exact ofBase_le_iff.mpr (by decide)

end PhiMeans.ChoiceFree
