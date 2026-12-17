module

public import PHI1ACFree.WeightedAtoms
public import PHI1ACFree.MaskCounting

@[expose] public section

namespace PHI1ACFree.TreeAtoms
open MaskAlgebra

theorem threshold_weight_pos {n : ℕ} (i k : Fin n) (hk : 0 < k.val) :
    0 < weight (threshold i k) := by
  simp only [weight, threshold, if_pos hk]
  apply Nat.sub_pos_of_lt
  have hp : 0 < 2^(k.val-1) := Nat.two_pow_pos _
  have hs : 2^(k.val-1) < 2^(k.val-1+1) := by
    rw [Nat.pow_succ]
    omega
  exact Nat.lt_of_lt_of_le hs
    (Nat.pow_le_pow_right (by decide) (by have := k.isLt; omega))

theorem accepts_mono {n : ℕ} {A B : Mask n} (h : Below A B) (ω : Atom n) :
    Accepts A ω → Accepts B ω := by
  rcases ω with ⟨i, U | k⟩
  · rintro ⟨hi, hU⟩
    exact ⟨(below_iff_bits A B).mp h i hi, below_trans hU h⟩
  · rintro ⟨hi, hk⟩
    exact ⟨(below_iff_bits A B).mp h i hi, lt_of_lt_of_le hk (card_mono h)⟩

theorem accepts_full {n : ℕ} (ω : Atom n) : Accepts (full n) ω := by
  rcases ω with ⟨i, U | k⟩
  · exact ⟨bit_full i, below_full U⟩
  · exact ⟨bit_full i, by simpa only [card_full] using k.isLt⟩

section Marginals
variable {K : Type*} [CommRing K]

def marginal {n : ℕ} (A : Mask n) : K :=
  atomSum (fun ω => if Accepts A ω then (weight ω : K) else 0)

def totalWeight (n : ℕ) : K := atomSum (fun ω : Atom n => (weight ω : K))

theorem principal_event_value {n : ℕ} (A U : Mask n) (i : Fin n)
    (hi : bit A i = true) :
    (if Accepts A (principal i U) then (weight (principal i U) : K) else 0) =
      if 0 < card U then if Below U (erase A i) then 1 else 0 else 0 := by
  by_cases hu : bit U i = false <;> by_cases hn : 0 < card U <;>
    by_cases hb : Below U A <;>
    simp [Accepts, principal, weight, hi, below_erase_iff, hu, hn, hb]

theorem principal_marginal {n : ℕ} (A : Mask n) (i : Fin n)
    (hi : bit A i = true) :
    sum (fun U => if Accepts A (principal i U) then (weight (principal i U) : K) else 0)
      = (2 : K) ^ (card A - 1) - 1 := by
  have he := card_erase_add_one A i hi
  have hc : card (erase A i) = card A - 1 := by omega
  calc
    _ = sum (fun U => if 0 < card U then
        if Below U (erase A i) then (1 : K) else 0 else 0) :=
      congrArg sum (funext (fun U => principal_event_value A U i hi))
    _ = _ := by rw [sum_nonempty_subsets, hc]

theorem threshold_prefix {n : ℕ} (i : Fin n) (a : ℕ) (ha : a ≤ n) (hap : 0 < a) :
    finSum (fun k : Fin n => if k.val < a then (weight (threshold i k) : K) else 0)
      = ((a - 1 : ℕ) : K) * (2 : K)^(n-1) - ((2 : K)^(a-1) - 1) := by
  cases n with
  | zero => exact Fin.elim0 i
  | succ m =>
    simp only [finSum, threshold, weight, Fin.val_zero, Nat.lt_irrefl,
      ↓reduceIte, Nat.cast_zero, ite_self, zero_add, Fin.val_succ,
      Nat.zero_lt_succ, Nat.add_sub_cancel]
    have he : (fun k : Fin m => if k.val + 1 < a then
        ((2^m - 2^k.val : ℕ) : K) else 0) =
        (fun k => if k.val < a - 1 then (2 : K)^m - (2 : K)^k.val else 0) := by
      funext k
      by_cases hk : k.val < a - 1
      · rw [if_pos (by omega), if_pos hk,
          Nat.cast_sub (Nat.pow_le_pow_right (by decide) (Nat.le_of_lt k.isLt)),
          Nat.cast_pow, Nat.cast_pow, Nat.cast_ofNat]
      · rw [if_neg (by omega), if_neg hk]
    rw [he, finSum_prefix_difference (by omega)]

theorem threshold_marginal {n : ℕ} (A : Mask n) (i : Fin n)
    (hi : bit A i = true) (ha : 0 < card A) :
    finSum (fun k => if Accepts A (threshold i k) then (weight (threshold i k) : K) else 0)
      = ((card A - 1 : ℕ) : K) * (2 : K)^(n-1) - ((2 : K)^(card A-1) - 1) := by
  have he : (fun k : Fin n => if Accepts A (threshold i k) then
      (weight (threshold i k) : K) else 0) =
      (fun k => if k.val < card A then (weight (threshold i k) : K) else 0) := by
    funext k
    simp only [Accepts, threshold, hi, true_and]
  rw [he, threshold_prefix i (card A) (card_le A) ha]

theorem rooted_marginal {n : ℕ} (A : Mask n) (i : Fin n) (ha : 0 < card A) :
    sum (fun U => if Accepts A (principal i U) then (weight (principal i U) : K) else 0) +
      finSum (fun k => if Accepts A (threshold i k) then (weight (threshold i k) : K) else 0)
      = (if bit A i = true then (1 : K) else 0) *
        (((card A - 1 : ℕ) : K) * (2 : K)^(n-1)) := by
  by_cases hi : bit A i = true
  · rw [principal_marginal A i hi, threshold_marginal A i hi ha, if_pos hi]
    ring
  · have hp : (sum (fun U => if Accepts A (principal i U) then
        (weight (principal i U) : K) else 0)) = 0 := by
      apply sum_eq_zero
      intro U
      simp only [Accepts, principal, hi, Bool.false_eq_true, false_and, ↓reduceIte]
    have ht : (finSum (fun k => if Accepts A (threshold i k) then
        (weight (threshold i k) : K) else 0)) = 0 := by
      apply finSum_eq_zero
      intro k
      simp only [Accepts, threshold, hi, Bool.false_eq_true, false_and, ↓reduceIte]
    rw [hp, ht, if_neg hi, zero_mul, zero_add]

theorem marginal_formula {n : ℕ} (A : Mask n) (ha : 0 < card A) :
    (marginal A : K) = (card A : K) * ((card A - 1 : ℕ) : K) * (2 : K)^(n-1) := by
  unfold marginal atomSum
  rw [show (fun i : Fin n =>
        sum (fun U => if Accepts A (principal i U) then (weight (principal i U) : K) else 0) +
        finSum (fun k => if Accepts A (threshold i k) then (weight (threshold i k) : K) else 0)) =
      (fun i => (if bit A i = true then (1 : K) else 0) *
        (((card A - 1 : ℕ) : K) * (2 : K)^(n-1))) from
      funext (fun i => rooted_marginal A i ha)]
  rw [finSum_mul_right, finSum_bit]
  ring

theorem totalWeight_formula (n : ℕ) (hn : 0 < n) :
    (totalWeight n : K) = (n : K) * ((n-1 : ℕ) : K) * (2 : K)^(n-1) := by
  have he : (marginal (full n) : K) = totalWeight n := by
    unfold marginal totalWeight
    apply congrArg atomSum
    funext ω
    rw [if_pos (accepts_full ω)]
  rw [← he, marginal_formula (full n) (by rw [card_full]; exact hn), card_full]

end Marginals
end PHI1ACFree.TreeAtoms
