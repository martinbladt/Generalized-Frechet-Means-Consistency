module

public import PHI1ACFree.MaskStructure

@[expose] public section

namespace PHI1ACFree.MaskAlgebra

theorem card_mono {n : ℕ} {A B : Mask n} (h : Below A B) : card A ≤ card B := by
  induction n with
  | zero => exact le_refl 0
  | succ n ih =>
    rcases A with ⟨a, A⟩
    rcases B with ⟨b, B⟩
    have ht := ih h.2
    have hh := h.1
    cases a <;> cases b <;> simp only [card, Bool.false_eq_true, ↓reduceIte] at *
    · omega
    · omega
    · exact False.elim (hh trivial)
    · omega

theorem below_erase_iff {n : ℕ} (U A : Mask n) (i : Fin n) :
    Below U (erase A i) ↔ bit U i = false ∧ Below U A := by
  constructor
  · intro h
    constructor
    · cases hu : bit U i with
      | false => rfl
      | true =>
        have hh := (below_iff_bits U (erase A i)).mp h i hu
        rw [bit_erase_same] at hh
        exact Bool.noConfusion hh
    · exact below_trans h (erase_below A i)
  · rintro ⟨hu, h⟩
    apply (below_iff_bits U (erase A i)).mpr
    intro j hj
    by_cases hji : j = i
    · subst j
      rw [hu] at hj
      exact Bool.noConfusion hj
    · rw [bit_erase_other A i j hji]
      exact (below_iff_bits U A).mp h j hj

section Counting

variable {K : Type*} [CommRing K]

theorem finSum_sub {n : ℕ} (f g : Fin n → K) :
    finSum (fun i => f i - g i) = finSum f - finSum g := by
  induction n with
  | zero => simp only [finSum, sub_self]
  | succ n ih => simp only [finSum, ih]; ring

theorem finSum_eq_zero {n : ℕ} (f : Fin n → K) (h : ∀ i, f i = 0) : finSum f = 0 := by
  rw [show f = fun _ => 0 from funext h, finSum_zero]

theorem finSum_bit {n : ℕ} (A : Mask n) :
    finSum (fun i => if bit A i = true then (1 : K) else 0) = (card A : K) := by
  induction n with
  | zero => simp only [finSum, card, Nat.cast_zero]
  | succ n ih =>
    rcases A with ⟨b, A⟩
    change (if b = true then (1 : K) else 0) +
      finSum (fun i : Fin n => if bit A i = true then (1 : K) else 0) =
      (((if b then 1 else 0) + card A : ℕ) : K)
    rw [ih]
    cases b <;> simp only [Bool.false_eq_true, ↓reduceIte, Nat.cast_add,
      Nat.cast_one, Nat.cast_zero]

theorem sum_subsets {n : ℕ} (A : Mask n) :
    sum (fun U => if Below U A then (1 : K) else 0) = (2 : K) ^ card A := by
  induction n with
  | zero => simp only [sum, Below, ↓reduceIte, card, pow_zero]
  | succ n ih =>
    rcases A with ⟨b, A⟩
    cases b
    · simp only [sum, Below, Bool.false_eq_true, false_implies, true_and,
        imp_false, not_true_eq_false, not_false_eq_true, false_and, ↓reduceIte, sum_zero, add_zero,
        card, zero_add, ih]
    · simp only [sum, Below, Bool.false_eq_true, false_implies, true_and,
        implies_true, ↓reduceIte, card, ih]
      rw [Nat.add_comm 1, pow_succ]
      ring

theorem sum_nonempty_subsets {n : ℕ} (A : Mask n) :
    sum (fun U => if 0 < card U then
      if Below U A then (1 : K) else 0 else 0) = (2 : K) ^ card A - 1 := by
  induction n with
  | zero => simp only [sum, card, Nat.lt_irrefl, ↓reduceIte, pow_zero, sub_self]
  | succ n ih =>
    rcases A with ⟨b, A⟩
    cases b
    · simp only [sum, card, Bool.false_eq_true, ↓reduceIte, zero_add,
        Below, false_implies, true_and, imp_false, not_true_eq_false, not_false_eq_true, false_and]
      have hz : (sum (fun U : Mask n =>
          if 0 < 1 + card U then (0 : K) else 0)) = 0 := by
        apply sum_eq_zero
        intro U
        split <;> rfl
      rw [hz, add_zero, ih]
    · simp only [sum, card, Bool.false_eq_true, ↓reduceIte, zero_add,
        Below, false_implies, true_and, implies_true]
      have hp : (fun U : Mask n => if 0 < 1 + card U then
          (if Below U A then (1 : K) else 0) else 0) =
          (fun U => if Below U A then 1 else 0) := by
        funext U
        rw [if_pos (by omega)]
      rw [hp, ih, sum_subsets, Nat.add_comm 1, pow_succ]
      ring

theorem finSum_prefix_one {m s : ℕ} (hs : s ≤ m) :
    finSum (fun k : Fin m => if k.val < s then (1 : K) else 0) = (s : K) := by
  induction m generalizing s with
  | zero =>
    have he : s = 0 := by omega
    subst s
    simp only [finSum, Nat.cast_zero]
  | succ m ih =>
    cases s with
    | zero =>
      simp only [Nat.not_lt_zero, ↓reduceIte, finSum_zero, Nat.cast_zero]
    | succ s =>
      simp only [finSum, Fin.val_zero, Nat.zero_lt_succ, ↓reduceIte,
        Fin.val_succ, Nat.succ_lt_succ_iff]
      rw [ih (by omega), Nat.cast_succ]
      ring

theorem finSum_prefix_pow {m s : ℕ} (hs : s ≤ m) :
    finSum (fun k : Fin m => if k.val < s then (2 : K)^k.val else 0)
      = (2 : K)^s - 1 := by
  induction m generalizing s with
  | zero =>
    have he : s = 0 := by omega
    subst s
    simp only [finSum, pow_zero, sub_self]
  | succ m ih =>
    cases s with
    | zero => simp only [Nat.not_lt_zero, ↓reduceIte, finSum_zero, pow_zero, sub_self]
    | succ s =>
      simp only [finSum, Fin.val_zero, Nat.zero_lt_succ, ↓reduceIte, pow_zero,
        Fin.val_succ, Nat.succ_lt_succ_iff]
      have he : (fun k : Fin m => if k.val < s then (2 : K)^(k.val+1) else 0) =
          (fun k => (if k.val < s then (2 : K)^k.val else 0) * 2) := by
        funext k
        by_cases hk : k.val < s
        · rw [if_pos hk, if_pos hk, pow_succ]
        · rw [if_neg hk, if_neg hk, zero_mul]
      rw [he, finSum_mul_right, ih (by omega), pow_succ]
      ring

theorem finSum_prefix_difference {m s : ℕ} (hs : s ≤ m) (C : K) :
    finSum (fun k : Fin m => if k.val < s then C - (2 : K)^k.val else 0)
      = (s : K)*C - ((2 : K)^s - 1) := by
  have he : (fun k : Fin m => if k.val < s then C - (2 : K)^k.val else 0) =
      (fun k => (if k.val < s then (1 : K) else 0)*C -
        (if k.val < s then (2 : K)^k.val else 0)) := by
    funext k
    by_cases hk : k.val < s
    · rw [if_pos hk, if_pos hk, if_pos hk, one_mul]
    · rw [if_neg hk, if_neg hk, if_neg hk, zero_mul, sub_self]
  rw [he, finSum_sub, finSum_mul_right, finSum_prefix_one hs, finSum_prefix_pow hs]

end Counting
end PHI1ACFree.MaskAlgebra
