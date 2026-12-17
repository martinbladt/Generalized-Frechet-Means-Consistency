module

public import PHI1ACFree.Native.ChoiceFreeExpTaylor
public import PHI1ACFree.Native.ChoiceFreeCutNorm
public import PHI1ACFree.Native.ChoiceFreeCutReciprocal
@[expose] public section

/-! # Cauchy products for the rational-input exponential -/

namespace PhiMeans.ChoiceFree

local notation "Q" => ConstructiveRational

-- Use the decidable rational order directly in the tail estimates.
private local instance (priority := 2000) orderedRationalRing : IsOrderedRing Q where
  toIsOrderedAddMonoid := ConstructiveRational.instIsOrderedAddMonoid
  zero_le_one := ConstructiveRational.zero_lt_fraction_one.le
  mul_le_mul_of_nonneg_left a ha b c hbc := by
    by_cases hz : a = 0
    · rw [hz, zero_mul, zero_mul]
    by_cases he : b = c
    · rw [he]
    have ha' : 0 < a := lt_of_not_ge fun h => hz (le_antisymm h ha)
    have hbc' : b < c := lt_of_not_ge fun h => he (le_antisymm hbc h)
    exact (mul_lt_mul_of_pos_left hbc' ha').le
  mul_le_mul_of_nonneg_right a ha b c hbc := by
    by_cases hz : a = 0
    · rw [hz, mul_zero, mul_zero]
    by_cases he : b = c
    · rw [he]
    have ha' : 0 < a := lt_of_not_ge fun h => hz (le_antisymm h ha)
    have hbc' : b < c := lt_of_not_ge fun h => he (le_antisymm hbc h)
    exact (mul_lt_mul_of_pos_right hbc' ha').le

private local instance (priority := 2000) addLeftReflectLE_of_orderedGroup
    {A : Type*} [AddCommGroup A] [Preorder A] [IsOrderedAddMonoid A] : AddLeftReflectLE A where
  le_of_add_le_add_left {a _ _} h := by
    have h' := IsOrderedAddMonoid.add_le_add_right _ _ h (-a)
    simpa only [← _root_.add_assoc, neg_add_cancel, _root_.zero_add] using h'

private local instance (priority := 2000) addRightReflectLE_of_orderedGroup
    {A : Type*} [AddCommGroup A] [Preorder A] [IsOrderedAddMonoid A] : AddRightReflectLE A where
  le_of_add_le_add_right {b _ _} h := by
    have h' := IsOrderedAddMonoid.add_le_add_left _ _ h (-b)
    simpa only [_root_.add_assoc, add_neg_cancel, _root_.add_zero] using h'

private theorem qOnePos : 0 < (1 : Q) :=
  ConstructiveRational.zero_lt_fraction_one

private local instance : NoMaxOrder Q :=
  ⟨fun a => ⟨a + 1, lt_add_of_pos_right a qOnePos⟩⟩

private theorem partialSum_congr_lt {f g : ℕ → Q} {n : ℕ}
    (h : ∀ i < n, f i = g i) : partialSum f n = partialSum g n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [partialSum, partialSum, ih (fun i hi => h i (Nat.lt_succ_of_lt hi)),
      h n (Nat.lt_succ_self n)]

private theorem partialSum_add_q (f g : ℕ → Q) (n : ℕ) :
    partialSum (fun i => f i + g i) n = partialSum f n + partialSum g n := by
  induction n with
  | zero => simp only [partialSum, add_zero]
  | succ n ih => simp only [partialSum, ih]; ac_rfl

private theorem partialSum_mul_left_q (a : Q) (f : ℕ → Q) (n : ℕ) :
    partialSum (fun i => a * f i) n = a * partialSum f n := by
  induction n with
  | zero => simp only [partialSum, mul_zero]
  | succ n ih => simp only [partialSum, ih, mul_add]

private theorem partialSum_shift_q (f : ℕ → Q) (n m : ℕ) :
    partialSum f (n + m) = partialSum f n + partialSum (fun j => f (n + j)) m := by
  induction m with
  | zero => simp only [partialSum, add_zero]
  | succ m ih => rw [Nat.add_succ, partialSum, partialSum, ih, add_assoc]

private theorem partialSum_succ_left_q (f : ℕ → Q) (n : ℕ) :
    partialSum f (n + 1) = f 0 + partialSum (fun i => f (i + 1)) n := by
  rw [Nat.add_comm n 1, partialSum_shift_q]
  simp only [show partialSum f 1 = f 0 from zero_add (f 0), Nat.add_comm 1]

private def diagonal (f g : ℕ → Q) (n : ℕ) : Q :=
  partialSum (fun i => f i * g (n - i)) (n + 1)

private def triangle (f g : ℕ → Q) (n : ℕ) : Q :=
  partialSum (fun i => f i * partialSum g (n - i)) n

private theorem triangle_succ (f g : ℕ → Q) (n : ℕ) :
    triangle f g (n + 1) = triangle f g n + diagonal f g n := by
  have hp :
      partialSum (fun i => f i * partialSum g (n + 1 - i)) n =
        partialSum (fun i => f i * partialSum g (n - i)) n +
          partialSum (fun i => f i * g (n - i)) n := by
    rw [← partialSum_add_q]
    apply partialSum_congr_lt
    intro i hi
    have he : n + 1 - i = (n - i) + 1 := by omega
    rw [he, partialSum, mul_add]
  unfold triangle diagonal
  change partialSum (fun i => f i * partialSum g (n + 1 - i)) n +
    f n * partialSum g (n + 1 - n) =
      partialSum (fun i => f i * partialSum g (n - i)) n +
        (partialSum (fun i => f i * g (n - i)) n + f n * g (n - n))
  rw [hp, show n + 1 - n = 1 by omega, Nat.sub_self,
    show partialSum g 1 = g 0 from zero_add _, add_assoc]

private theorem cast_mul_expTaylorTerm_succ (x : Q) (n : ℕ) :
    ((n + 1 : ℕ) : Q) * expTaylorTerm x (n + 1) = x * expTaylorTerm x n := by
  rw [expTaylorTerm]
  calc
    _ = (natReciprocal n * ((n + 1 : ℕ) : Q)) * (x * expTaylorTerm x n) := by ac_rfl
    _ = _ := by rw [natReciprocal_mul_cast, one_mul]

-- The Taylor recurrence proves the binomial coefficient identity without using
-- the classical finite-set binomial theorem.
private theorem diagonal_expTaylorTerm (x y : Q) (n : ℕ) :
    diagonal (expTaylorTerm x) (expTaylorTerm y) n = expTaylorTerm (x + y) n := by
  induction n with
  | zero => simp only [diagonal, partialSum, Nat.sub_zero, expTaylorTerm, mul_one, zero_add]
  | succ n ih =>
    let f := expTaylorTerm x
    let g := expTaylorTerm y
    have hsum : ((n + 1 : ℕ) : Q) * diagonal f g (n + 1) =
        partialSum (fun i => (i : Q) * (f i * g (n + 1 - i))) (n + 2) +
          partialSum (fun i => ((n + 1 - i : ℕ) : Q) * (f i * g (n + 1 - i))) (n + 2) := by
      unfold diagonal
      rw [← partialSum_mul_left_q, ← partialSum_add_q]
      apply partialSum_congr_lt
      intro i hi
      have hN : i + (n + 1 - i) = n + 1 := Nat.add_sub_of_le (by omega)
      rw [← add_mul, ← Nat.cast_add, hN]
    have hleft : partialSum (fun i => (i : Q) * (f i * g (n + 1 - i))) (n + 2) =
        x * diagonal f g n := by
      rw [partialSum_succ_left_q, Nat.cast_zero, zero_mul, zero_add]
      unfold diagonal
      rw [← partialSum_mul_left_q]
      apply partialSum_congr_lt
      intro i _
      have hN : n + 1 - (i + 1) = n - i := Nat.succ_sub_succ_eq_sub _ _
      rw [hN, ← mul_assoc, cast_mul_expTaylorTerm_succ x i, mul_assoc]
    have hright :
        partialSum (fun i => ((n + 1 - i : ℕ) : Q) * (f i * g (n + 1 - i))) (n + 2) =
          y * diagonal f g n := by
      change partialSum (fun i => ((n + 1 - i : ℕ) : Q) * (f i * g (n + 1 - i))) (n + 1) +
        ((n + 1 - (n + 1) : ℕ) : Q) * (f (n + 1) * g (n + 1 - (n + 1))) = _
      rw [Nat.sub_self, Nat.cast_zero, zero_mul, add_zero]
      unfold diagonal
      rw [← partialSum_mul_left_q]
      apply partialSum_congr_lt
      intro i hi
      have hi' : n + 1 - i = (n - i) + 1 := by omega
      rw [hi', mul_left_comm ((n - i + 1 : ℕ) : Q), cast_mul_expTaylorTerm_succ y,
        ← mul_assoc, mul_comm (f i) y, mul_assoc]
    have hweighted : ((n + 1 : ℕ) : Q) * diagonal f g (n + 1) =
        ((n + 1 : ℕ) : Q) * expTaylorTerm (x + y) (n + 1) := by
      rw [hsum, hleft, hright, ← add_mul, cast_mul_expTaylorTerm_succ]
      exact congrArg ((x + y) * ·) ih
    simpa only [← mul_assoc, natReciprocal_mul_cast, one_mul] using
      congrArg (natReciprocal n * ·) hweighted

/-- The Taylor sum at x+y equals the triangular Cauchy product of the two
rational Taylor series. -/
theorem expTaylorPartialSum_eq_triangle (x y : Q) (n : ℕ) :
    expTaylorPartialSum (x + y) n =
      partialSum (fun i => expTaylorTerm x i * expTaylorPartialSum y (n - i)) n := by
  change expTaylorPartialSum (x + y) n = triangle (expTaylorTerm x) (expTaylorTerm y) n
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [triangle_succ, diagonal_expTaylorTerm, ← ih]
    rfl

private theorem partialSum_sub_q (f g : ℕ → Q) (n : ℕ) :
    partialSum (fun i => f i - g i) n = partialSum f n - partialSum g n := by
  induction n with
  | zero => simp only [partialSum, sub_zero]
  | succ n ih =>
    simp only [partialSum, ih]
    abel

private theorem partialSum_mono_lt_q {f g : ℕ → Q} {n : ℕ}
    (h : ∀ i < n, f i ≤ g i) : partialSum f n ≤ partialSum g n := by
  induction n with
  | zero => exact le_rfl
  | succ n ih =>
    apply _root_.add_le_add (ih (fun i hi => h i (Nat.lt_succ_of_lt hi)))
    exact h n (Nat.lt_succ_self n)

private theorem partialSum_nonneg_lt_q {f : ℕ → Q} {n : ℕ}
    (h : ∀ i < n, 0 ≤ f i) : 0 ≤ partialSum f n := by
  induction n with
  | zero => exact le_rfl
  | succ n ih =>
    exact add_nonneg (ih (fun i hi => h i (Nat.lt_succ_of_lt hi))) (h n (Nat.lt_succ_self n))

private theorem abs_partialSum_le (f : ℕ → Q) (n : ℕ) :
    |partialSum f n| ≤ partialSum (fun i => |f i|) n := by
  induction n with
  | zero => rw [partialSum, partialSum, abs_zero]
  | succ n ih =>
    exact (abs_add_le _ _).trans (_root_.add_le_add ih le_rfl)

/-- Absolute Taylor terms are the Taylor terms at the absolute value of the input. -/
theorem abs_expTaylorTerm (x : Q) (n : ℕ) :
    |expTaylorTerm x n| = expTaylorTerm |x| n := by
  induction n with
  | zero => rw [expTaylorTerm, expTaylorTerm, abs_of_nonneg qOnePos.le]
  | succ n ih =>
    rw [expTaylorTerm, expTaylorTerm, abs_mul, abs_mul, ih,
      abs_of_nonneg (natReciprocal_pos n).le]

theorem expTaylorTerm_nonneg {x : Q} (hx : 0 ≤ x) (n : ℕ) :
    0 ≤ expTaylorTerm x n := by
  rw [← abs_of_nonneg hx, ← abs_expTaylorTerm]
  exact abs_nonneg _

private theorem partialSum_abs_expTaylor (x : Q) (n : ℕ) :
    partialSum (fun i => |expTaylorTerm x i|) n = expTaylorPartialSum |x| n :=
  partialSum_congr_lt fun i _ => abs_expTaylorTerm x i

private theorem abs_expTaylorPartialSum_le (x : Q) (n : ℕ) :
    |expTaylorPartialSum x n| ≤ expTaylorPartialSum |x| n :=
  (abs_partialSum_le _ _).trans (partialSum_abs_expTaylor x n).le

private theorem expTaylorPartialSum_mono_indices {x : Q} (hx : 0 ≤ x) {n m : ℕ}
    (hnm : n ≤ m) : expTaylorPartialSum x n ≤ expTaylorPartialSum x m := by
  unfold expTaylorPartialSum
  rw [← Nat.add_sub_of_le hnm, partialSum_shift_q]
  exact le_add_of_nonneg_right (partialSum_nonneg_lt_q (fun i _ => expTaylorTerm_nonneg hx _))

private theorem expTaylorPartialSum_abs_bounded (x : Q) :
    ∃ B : Q, 0 < B ∧ ∀ n : ℕ, expTaylorPartialSum |x| n ≤ B := by
  obtain ⟨K, hK⟩ := isBaseCauchy_expTaylorPartialSum |x| 1 qOnePos
  have hK_nonneg : 0 ≤ expTaylorPartialSum |x| K :=
    partialSum_nonneg_lt_q fun i _ => expTaylorTerm_nonneg (abs_nonneg x) i
  refine ⟨expTaylorPartialSum |x| K + 1, add_pos_of_nonneg_of_pos hK_nonneg qOnePos, ?_⟩
  intro n
  rcases Nat.le_total K n with hn | hn
  · exact (hK n hn K le_rfl).le
  · exact (expTaylorPartialSum_mono_indices (abs_nonneg x) hn).trans
      (le_add_of_nonneg_right qOnePos.le)

private theorem expTaylorAbsoluteTail_small (x : Q) (ε : Q) (hε : 0 < ε) :
    ∃ K : ℕ, ∀ n ≥ K, ∀ m : ℕ,
      partialSum (fun j => |expTaylorTerm x (n + j)|) m ≤ ε := by
  obtain ⟨K, hK⟩ := isBaseCauchy_expTaylorPartialSum |x| ε hε
  refine ⟨K, fun n hn m => ?_⟩
  have hdiff : expTaylorPartialSum |x| (n + m) - expTaylorPartialSum |x| n < ε :=
    (sub_lt_iff_lt_add').mpr (hK (n + m) (hn.trans (Nat.le_add_right n m)) n hn)
  unfold expTaylorPartialSum at hdiff
  rw [partialSum_shift_q, add_comm, add_sub_cancel_right] at hdiff
  exact ((partialSum_congr_lt (fun i _ => abs_expTaylorTerm x (n + i))).trans_le hdiff.le)

private theorem abs_sub_le_bounded {a b B : Q} (ha : |a| ≤ B) (hb : |b| ≤ B) :
    |a - b| ≤ B + B := by
  rw [sub_eq_add_neg]
  exact (abs_add_le _ _).trans (_root_.add_le_add ha ((abs_neg b).trans_le hb))

private theorem abs_sub_le_of_cauchy {f : ℕ → Q} {N n m : ℕ} {ε : Q}
    (h : ∀ k ≥ N, ∀ l ≥ N, f k < f l + ε) (hn : N ≤ n) (hm : N ≤ m) :
    |f n - f m| ≤ ε := by
  apply abs_le.mpr
  constructor
  · have h' := (sub_lt_iff_lt_add').mpr (h m hm n hn)
    exact neg_le_of_neg_le (by simpa only [neg_sub] using h'.le)
  · exact ((sub_lt_iff_lt_add').mpr (h n hn m hm)).le

/-- The diagonal truncation and the rectangular truncation have vanishing
difference. Only an absolutely summable Taylor tail and a Cauchy Taylor prefix
are needed for the estimate. -/
theorem expTaylorPartialSum_add_error (x y : Q) (ε : Q) (hε : 0 < ε) :
    ∃ N : ℕ, ∀ n ≥ N,
      |expTaylorPartialSum (x + y) n - expTaylorPartialSum x n * expTaylorPartialSum y n| ≤ ε := by
  obtain ⟨Bx, hBx, hX⟩ := expTaylorPartialSum_abs_bounded x
  obtain ⟨By, hBy, hY⟩ := expTaylorPartialSum_abs_bounded y
  let B := Bx + (By + By)
  have hB : 0 < B := add_pos hBx (add_pos hBy hBy)
  let δ := fieldRatio ε B
  have hδ : 0 < δ := fieldRatio_pos hε hB
  have hδε : δ * B = ε := fieldRatio_mul_cancel ε B hB.ne'
  obtain ⟨Kx, hKx⟩ := expTaylorAbsoluteTail_small x δ hδ
  obtain ⟨Ky, hKy⟩ := isBaseCauchy_expTaylorPartialSum y δ hδ
  refine ⟨Kx + Ky, fun n hn => ?_⟩
  let f := fun i : ℕ =>
    expTaylorTerm x i * (expTaylorPartialSum y (n - i) - expTaylorPartialSum y n)
  have hnX : Kx ≤ n := (Nat.le_add_right Kx Ky).trans hn
  have hnY : Ky ≤ n := (Nat.le_add_left Ky Kx).trans hn
  have hdiff :
      expTaylorPartialSum (x + y) n -
        expTaylorPartialSum x n * expTaylorPartialSum y n = partialSum f n := by
    rw [expTaylorPartialSum_eq_triangle]
    unfold f
    simp only [mul_sub, partialSum_sub_q]
    conv_lhs => rw [mul_comm (expTaylorPartialSum x n)]
    rw [show expTaylorPartialSum x n = partialSum (expTaylorTerm x) n from rfl,
      ← partialSum_mul_left_q (expTaylorPartialSum y n) (expTaylorTerm x)]
    congr 1
    apply partialSum_congr_lt
    intro i _
    exact mul_comm _ _
  have hterm (i : ℕ) : |f i| =
      |expTaylorTerm x i| * |expTaylorPartialSum y (n - i) - expTaylorPartialSum y n| :=
    abs_mul _ _
  have hprefix : partialSum (fun i => |f i|) Kx ≤ δ * Bx := calc
    _ ≤ partialSum (fun i => δ * |expTaylorTerm x i|) Kx := by
      apply partialSum_mono_lt_q
      intro i hi
      have hiY : Ky ≤ n - i := by omega
      rw [hterm, mul_comm δ]
      exact mul_le_mul_of_nonneg_left (abs_sub_le_of_cauchy hKy hiY hnY) (abs_nonneg _)
    _ = δ * expTaylorPartialSum |x| Kx := by
      rw [partialSum_mul_left_q, partialSum_abs_expTaylor]
    _ ≤ _ := mul_le_mul_of_nonneg_left (hX Kx) hδ.le
  have htail : partialSum (fun j => |f (Kx + j)|) (n - Kx) ≤ δ * (By + By) := calc
    _ ≤ partialSum (fun j => (By + By) * |expTaylorTerm x (Kx + j)|) (n - Kx) := by
      apply partialSum_mono_lt_q
      intro j _
      rw [hterm, mul_comm (By + By)]
      have hy (k : ℕ) : |expTaylorPartialSum y k| ≤ By :=
        (abs_expTaylorPartialSum_le y k).trans (hY k)
      exact mul_le_mul_of_nonneg_left (abs_sub_le_bounded (hy _) (hy _)) (abs_nonneg _)
    _ = (By + By) * partialSum (fun j => |expTaylorTerm x (Kx + j)|) (n - Kx) :=
      partialSum_mul_left_q _ _ _
    _ ≤ (By + By) * δ :=
      mul_le_mul_of_nonneg_left (hKx Kx le_rfl (n - Kx)) (add_nonneg hBy.le hBy.le)
    _ = _ := mul_comm _ _
  rw [hdiff]
  calc
    _ ≤ partialSum (fun i => |f i|) n := abs_partialSum_le _ _
    _ = partialSum (fun i => |f i|) Kx + partialSum (fun j => |f (Kx + j)|) (n - Kx) := by
      conv_lhs => rw [← Nat.add_sub_of_le hnX]
      exact partialSum_shift_q _ _ _
    _ ≤ δ * Bx + δ * (By + By) := _root_.add_le_add hprefix htail
    _ = ε := by rw [← mul_add]; exact hδε

private theorem baseConvergesTo_of_abs_difference {f g : ℕ → Q} {x : CutReal}
    (hf : BracketedReal.BaseConvergesTo f x)
    (hfg : ∀ ε > 0, ∃ N : ℕ, ∀ n ≥ N, |g n - f n| ≤ ε) :
    BracketedReal.BaseConvergesTo g x := by
  intro ε hε
  have hTwo : (0 : Q) < 1 + 1 := add_pos qOnePos qOnePos
  let δ := fieldRatio ε (1 + 1)
  have hδ : 0 < δ := fieldRatio_pos hε hTwo
  have hδε : δ + δ = ε := by
    simpa only [mul_add, mul_one] using fieldRatio_mul_cancel ε (1 + 1) hTwo.ne'
  obtain ⟨Nf, hNf⟩ := hf δ hδ
  obtain ⟨Ng, hNg⟩ := hfg δ hδ
  refine ⟨max Nf Ng, fun n hn => ?_⟩
  have hb := hNf n ((Nat.le_max_left Nf Ng).trans hn)
  have hclose := abs_le.mp (hNg n ((Nat.le_max_right Nf Ng).trans hn))
  have hg : g n ≤ f n + δ := (sub_le_iff_le_add').mp hclose.2
  have hf' : f n ≤ g n + δ :=
    (sub_le_iff_le_add').mp (by simpa only [neg_sub, neg_neg] using (neg_le_neg hclose.1))
  have hl : g n - ε ≤ f n - δ := by
    rw [← hδε]
    calc
      _ = (g n - δ) - δ := (sub_sub _ _ _).symm
      _ ≤ _ := sub_le_sub_right ((sub_le_iff_le_add).mpr hg) _
  have hu : f n + δ ≤ g n + ε := by
    rw [← hδε, ← _root_.add_assoc]
    exact add_le_add_left hf' _
  exact ⟨(BracketedReal.ofBase_le_iff.mpr hl).trans hb.1,
    hb.2.trans (BracketedReal.ofBase_le_iff.mpr hu)⟩

/-- The rational-input exponential is a homomorphism from addition to
multiplication of bracketed real cuts. -/
theorem expTaylorLimit_add (x y : Q) :
    expTaylorLimit (x + y) = expTaylorLimit x * expTaylorLimit y := by
  have hx := BracketedReal.cutConvergesTo_ofBase_iff.mpr (baseConvergesTo_expTaylorLimit x)
  have hy := BracketedReal.cutConvergesTo_ofBase_iff.mpr (baseConvergesTo_expTaylorLimit y)
  have hxy : BracketedReal.CutConvergesTo
      (fun n => BracketedReal.ofBase (expTaylorPartialSum x n * expTaylorPartialSum y n))
      (expTaylorLimit x * expTaylorLimit y) := by
    simpa only [BracketedReal.ofBase_mul] using hx.mul hy
  exact (baseConvergesTo_expTaylorLimit (x + y)).unique
    (baseConvergesTo_of_abs_difference
      (BracketedReal.cutConvergesTo_ofBase_iff.mp hxy) (expTaylorPartialSum_add_error x y))

theorem expTaylorLimit_zero : expTaylorLimit 0 = 1 := by
  have hterm (n : ℕ) : expTaylorTerm 0 (n + 1) = 0 := by
    rw [expTaylorTerm, mul_zero, zero_mul]
  have hsum (n : ℕ) : expTaylorPartialSum 0 (n + 1) = 1 := by
    induction n with
    | zero => change 0 + 1 = (1 : Q); exact zero_add _
    | succ n ih =>
      change expTaylorPartialSum 0 (n + 1) + expTaylorTerm 0 (n + 1) = 1
      rw [ih, hterm, add_zero]
  apply (baseConvergesTo_expTaylorLimit 0).unique
  intro ε hε
  refine ⟨1, fun n hn => ?_⟩
  have he : expTaylorPartialSum 0 n = 1 := by
    cases n with
    | zero => cases hn
    | succ n => exact hsum n
  rw [he]
  exact ⟨BracketedReal.ofBase_le_iff.mpr (sub_le_self _ hε.le),
    BracketedReal.ofBase_le_iff.mpr (le_add_of_nonneg_right hε.le)⟩

/-- On the nonnegative axis the first two Taylor terms are a lower bound. -/
theorem expTaylorLimit_one_add_le {x : Q} (hx : 0 ≤ x) :
    BracketedReal.ofBase (1 + x) ≤ expTaylorLimit x := by
  have hrec : natReciprocal 0 = 1 := by
    simpa only [Nat.zero_add, Nat.cast_one, mul_one] using natReciprocal_mul_cast 0
  have hsum : expTaylorPartialSum x 2 = 1 + x := by
    change 0 + 1 + (1 * x * natReciprocal 0) = 1 + x
    rw [hrec, zero_add, one_mul, mul_one]
  intro q hq
  have hq' : q < 1 + x := hq
  obtain ⟨δ, hδ, hδ'⟩ := exists_between (sub_pos.mpr hq')
  obtain ⟨N, hN⟩ := baseConvergesTo_expTaylorLimit x δ hδ
  have hsn := expTaylorPartialSum_mono_indices hx (Nat.le_max_right N 2)
  rw [hsum] at hsn
  apply (hN (max N 2) (Nat.le_max_left N 2)).1 q
  exact ((lt_sub_iff_add_lt).mpr ((lt_sub_iff_add_lt').mp hδ')).trans_le
    (sub_le_sub_right hsn δ)

private theorem expTaylorLimit_hasPositiveLowerBound_of_nonneg {x : Q} (hx : 0 ≤ x) :
    BracketedReal.HasPositiveLowerBound (expTaylorLimit x) := by
  obtain ⟨r, hr, hrl⟩ := BracketedReal.ofBase_hasPositiveLowerBound
    (add_pos_of_pos_of_nonneg qOnePos hx)
  exact ⟨r, hr, expTaylorLimit_one_add_le hx r hrl⟩

/-- The exponential at any rational input has a positive rational lower witness. -/
theorem expTaylorLimit_hasPositiveLowerBound (x : Q) :
    BracketedReal.HasPositiveLowerBound (expTaylorLimit x) := by
  by_cases hx : 0 ≤ x
  · exact expTaylorLimit_hasPositiveLowerBound_of_nonneg hx
  have hr := expTaylorLimit_hasPositiveLowerBound_of_nonneg (neg_nonneg.mpr (le_of_not_ge hx))
  have hprod : expTaylorLimit (-x) * expTaylorLimit x = 1 := by
    rw [← expTaylorLimit_add, neg_add_cancel, expTaylorLimit_zero]
  have hrec := BracketedReal.reciprocalPositive_signedMul hr
  have he : expTaylorLimit x = BracketedReal.reciprocalPositive _ hr := calc
    _ = (BracketedReal.reciprocalPositive _ hr * expTaylorLimit (-x)) * expTaylorLimit x := by
      rw [hrec, one_mul]
    _ = _ := by rw [mul_assoc, hprod, mul_one]
  rw [he]
  exact BracketedReal.reciprocalPositive_hasPositiveLowerBound hr

/-- A positive base lower bound on the exponential gives a quantitative
lower bound on its growth over any nonnegative rational increment. -/
theorem expTaylorLimit_add_ofBase_mul_le {a b r : Q} (hab : a ≤ b) (hr : 0 ≤ r)
    (hra : BracketedReal.ofBase r ≤ expTaylorLimit a) :
    expTaylorLimit a + BracketedReal.ofBase (r * (b - a)) ≤ expTaylorLimit b := by
  let d := b - a
  have hd : 0 ≤ d := sub_nonneg.mpr hab
  have hr' : (0 : CutReal) ≤ BracketedReal.ofBase r := BracketedReal.ofBase_le_iff.mpr hr
  have hadd : expTaylorLimit a * expTaylorLimit d = expTaylorLimit b := by
    rw [← expTaylorLimit_add, _root_.add_comm a d]
    change expTaylorLimit (b - a + a) = _
    rw [sub_add_cancel]
  have h1 : (0 : CutReal) ≤ BracketedReal.ofBase (1 + d) :=
    BracketedReal.ofBase_le_iff.mpr (add_nonneg qOnePos.le hd)
  have hb := BracketedReal.mul_le_mul_of_nonnegative
    (hr'.trans hra) h1 le_rfl (expTaylorLimit_one_add_le hd)
  rw [hadd, BracketedReal.ofBase_add, mul_add,
    show (BracketedReal.ofBase (1 : Q) : CutReal) = 1 from rfl, mul_one] at hb
  have hmul := BracketedReal.mul_le_mul_of_nonnegative
    hr' (BracketedReal.ofBase_le_iff.mpr hd) hra le_rfl
  rw [← BracketedReal.ofBase_mul] at hmul
  exact (_root_.add_le_add (le_refl (expTaylorLimit a)) hmul).trans hb

/-- The rational-input exponential is strictly increasing. -/
theorem expTaylorLimit_strictMono : StrictMono expTaylorLimit := by
  intro a b hab
  let d := b - a
  have hd : 0 < d := sub_pos.mpr hab
  obtain ⟨r, hr, hra⟩ := expTaylorLimit_hasPositiveLowerBound a
  have hbound : expTaylorLimit a + BracketedReal.ofBase (r * d) ≤ expTaylorLimit b :=
    expTaylorLimit_add_ofBase_mul_le hab.le hr.le (BracketedReal.ofBase_le_of_lower hra)
  apply lt_of_le_of_ne
  · exact (le_add_of_nonneg_right (BracketedReal.ofBase_le_iff.mpr (mul_pos hr hd).le)).trans hbound
  · intro he
    rw [← he] at hbound
    have himposs : (BracketedReal.ofBase (r * d) : CutReal) ≤ 0 := by
      apply le_of_add_le_add_left (a := expTaylorLimit a)
      simpa only [add_zero] using hbound
    exact (not_le_of_gt (mul_pos hr hd)) (BracketedReal.ofBase_le_iff.mp himposs)

end PhiMeans.ChoiceFree
