module

public import PHI1ACFree.UltrametricHierarchy

@[expose] public section

/-! # Fixed Boolean-mask coordinates for cluster drops

Displayed hierarchy coefficients are aggregated into the same coefficient
vector on all masks. The Boolean incidence transform has an explicit recursive
inverse. All indexing and summation are finite data.
-/

namespace PHI1ACFree.ClusterHeights

open MaskAlgebra

private instance maskEquality {n : ℕ} : DecidableEq (Mask n) := maskDecidableEq n

private instance memberDecision {n : ℕ} (i : Fin n) (A : Mask n) :
    Decidable (Member i A) := inferInstanceAs (Decidable (bit A i = true))

private instance anyDecision {n : ℕ} (P : Fin n → Prop) [DecidablePred P] :
    Decidable (∃ i, P i) := finiteAny P (fun _ => inferInstance)

section Algebra

variable {K : Type*} [CommRing K]

theorem mask_sum_single {n : ℕ} (A : Mask n) (x : K) :
    sum (fun B => if B = A then x else 0) = x := by
  induction n with
  | zero =>
    cases A
    change (if (PUnit.unit : PUnit) = PUnit.unit then x else 0) = x
    exact if_pos rfl
  | succ n ih =>
    rcases A with ⟨b, A⟩
    have hs (b : Bool) (B : Mask n) :
        (if ((b, B) : Mask (n+1)) = (b, A) then x else 0) =
        (if B = A then x else 0) := by
      by_cases h : B = A
      · subst B
        rw [if_pos rfl, if_pos rfl]
      · have hh : ((b, B) : Mask (n+1)) ≠ (b, A) := fun e => h (congrArg Prod.snd e)
        rw [if_neg hh, if_neg h]
    have hc (b c : Bool) (hbc : b ≠ c) (B : Mask n) :
        (if ((b, B) : Mask (n+1)) = (c, A) then x else 0) = 0 :=
      if_neg (fun e => hbc (congrArg Prod.fst e))
    cases b
    · change (sum (fun B => if ((false, B) : Mask (n+1)) = (false, A) then x else 0) +
        sum (fun B => if ((true, B) : Mask (n+1)) = (false, A) then x else 0)) = x
      rw [show (fun B : Mask n => if ((false, B) : Mask (n+1)) = (false, A) then x else 0) =
          (fun B => if B = A then x else 0) from funext (hs false)]
      rw [sum_eq_zero _ (hc true false (by decide)), ih, add_zero]
    · change (sum (fun B => if ((false, B) : Mask (n+1)) = (true, A) then x else 0) +
        sum (fun B => if ((true, B) : Mask (n+1)) = (true, A) then x else 0)) = x
      rw [show (fun B : Mask n => if ((true, B) : Mask (n+1)) = (true, A) then x else 0) =
          (fun B => if B = A then x else 0) from funext (hs true)]
      rw [sum_eq_zero _ (hc false true (by decide)), ih, zero_add]

theorem finSum_eq_zero {k : ℕ} (f : Fin k → K) (h : ∀ i, f i = 0) : finSum f = 0 := by
  rw [show f = fun _ => 0 from funext h, finSum_zero]

theorem finSum_sub {k : ℕ} (f g : Fin k → K) :
    finSum (fun i => f i - g i) = finSum f - finSum g := by
  induction k with
  | zero => simp only [finSum, sub_self]
  | succ k ih => simp only [finSum, ih]; ring

def aggregate {n k : ℕ} (F : Fin k → Mask n) (w : Fin k → K) (A : Mask n) : K :=
  finSum (fun b => if F b = A then w b else 0)

theorem aggregate_eq_zero_of_absent {n k : ℕ} (F : Fin k → Mask n) (w : Fin k → K)
    {A : Mask n} (h : ∀ b, F b ≠ A) : aggregate F w A = 0 := by
  apply finSum_eq_zero
  intro b
  exact if_neg (h b)

theorem aggregate_nonzero_has_index {n k : ℕ} (F : Fin k → Mask n) (w : Fin k → K)
    {A : Mask n} (h : aggregate F w A ≠ 0) : ∃ b, F b = A := by
  by_cases he : ∃ b, F b = A
  · exact he
  · exact False.elim (h (aggregate_eq_zero_of_absent F w (fun b hb => he ⟨b, hb⟩)))

theorem sum_aggregate_mul {n k : ℕ} (F : Fin k → Mask n) (w : Fin k → K)
    (g : Mask n → K) : sum (fun A => aggregate F w A * g A) =
      finSum (fun b => w b * g (F b)) := by
  have he : (fun A => aggregate F w A * g A) =
      fun A => finSum (fun b => if A = F b then w b * g (F b) else 0) := by
    funext A
    unfold aggregate
    rw [← finSum_mul_right]
    apply congrArg finSum
    funext b
    by_cases h : F b = A
    · subst A
      rw [if_pos rfl, if_pos rfl]
    · have h' : A ≠ F b := fun he => h he.symm
      simp only [if_neg h, if_neg h', zero_mul]
  rw [he, ← finSum_sum_swap]
  apply congrArg finSum
  funext b
  exact mask_sum_single (F b) (w b * g (F b))

def pairSum {n : ℕ} (a : Mask n → K) (i j : Fin n) : K :=
  sum (fun A => if Member i A ∧ Member j A then a A else 0)

def coefficientPoint {n : ℕ} (H : K) (a : Mask n → K) : Fin n → Fin n → K :=
  fun i j => if i = j then 0 else H - pairSum a i j

theorem pairSum_aggregate {n k : ℕ} (F : Fin k → Mask n) (w : Fin k → K)
    (i j : Fin n) : pairSum (aggregate F w) i j =
      finSum (fun b => if Member i (F b) ∧ Member j (F b) then w b else 0) := by
  have he (A : Mask n) :
      (if Member i A ∧ Member j A then aggregate F w A else 0) =
      aggregate F w A * (if Member i A ∧ Member j A then 1 else 0) := by
    split <;> simp only [mul_one, mul_zero]
  unfold pairSum
  rw [show (fun A => if Member i A ∧ Member j A then aggregate F w A else 0) =
      (fun A => aggregate F w A * (if Member i A ∧ Member j A then 1 else 0)) from funext he]
  rw [sum_aggregate_mul]
  apply congrArg finSum
  funext b
  split <;> simp_all only [mul_one, mul_zero]

theorem coefficientPoint_aggregate {n k : ℕ} (F : Fin k → Mask n) (H : K)
    (w : Fin k → K) : coefficientPoint H (aggregate F w) = dropPoint F H w := by
  funext i j
  unfold coefficientPoint dropPoint
  rw [pairSum_aggregate]
  rfl

/-- Explicit inverse of the Boolean upper-incidence transform. -/
def mobius : {n : ℕ} → (Mask n → K) → Mask n → K
  | 0, f, _ => f PUnit.unit
  | n+1, f, A => if A.1 then mobius (fun B : Mask n => f (true, B)) A.2
      else mobius (fun B : Mask n => f (false, B) - f (true, B)) A.2

theorem mobius_true {n : ℕ} (f : Mask (n+1) → K) (A : Mask n) :
    mobius f (true, A) = mobius (fun B => f (true, B)) A := rfl

theorem mobius_false {n : ℕ} (f : Mask (n+1) → K) (A : Mask n) :
    mobius f (false, A) = mobius (fun B => f (false, B) - f (true, B)) A := rfl

theorem zeta_mobius {n : ℕ} (f : Mask n → K) (A : Mask n) :
    zeta (mobius f) A = f A := by
  induction n with
  | zero => cases A; simp only [zeta, sum, Below, if_pos trivial, mobius]
  | succ n ih =>
    rcases A with ⟨b, A⟩
    cases b
    · rw [zeta_false]
      change zeta (mobius (fun B => f (false, B) - f (true, B))) A +
        zeta (mobius (fun B => f (true, B))) A = _
      rw [ih, ih, sub_add_cancel]
    · rw [zeta_true]
      exact ih (fun B => f (true, B)) A

theorem zeta_sub {n : ℕ} (a b : Mask n → K) (A : Mask n) :
    zeta (fun B => a B - b B) A = zeta a A - zeta b A := by
  unfold zeta
  rw [← sum_sub]
  apply congrArg sum
  funext B
  by_cases h : Below A B
  · simp only [if_pos h]
  · simp only [if_neg h, sub_self]

theorem mobius_zeta {n : ℕ} (a : Mask n → K) (A : Mask n) :
    mobius (zeta a) A = a A := by
  have hz : ∀ B, zeta (fun C => mobius (zeta a) C - a C) B = 0 := by
    intro B
    rw [zeta_sub, zeta_mobius, sub_self]
  exact sub_eq_zero.mp (zero_of_conditional_zeta _ (fun B => Or.inr (hz B)) A)

theorem mobius_full {n : ℕ} (f : Mask n → K) : mobius f (full n) = f (full n) := by
  induction n with
  | zero => rfl
  | succ n ih => exact ih (fun A => f (true, A))

end Algebra

section Ordered

variable {K : Type*} [CommRing K] [PartialOrder K] [IsOrderedRing K]

theorem mask_sum_nonnegative {n : ℕ} (f : Mask n → K) (h : ∀ A, 0 ≤ f A) :
    0 ≤ sum f := by
  induction n with
  | zero => exact h PUnit.unit
  | succ n ih =>
    exact add_nonneg (ih _ (fun A => h (false, A)))
      (ih _ (fun A => h (true, A)))

theorem mask_sum_mono {n : ℕ} (f g : Mask n → K) (h : ∀ A, f A ≤ g A) :
    sum f ≤ sum g := by
  induction n with
  | zero => exact h PUnit.unit
  | succ n ih =>
    exact add_le_add (ih _ _ (fun A => h (false, A)))
      (ih _ _ (fun A => h (true, A)))

theorem finSum_nonnegative {k : ℕ} (f : Fin k → K) (h : ∀ i, 0 ≤ f i) :
    0 ≤ finSum f := by
  induction k with
  | zero => exact le_rfl
  | succ k ih => exact add_nonneg (h 0) (ih _ (fun i => h i.succ))

structure ValidCoefficients {n : ℕ} (a : Mask n → K) : Prop where
  nonnegative : ∀ A, 0 ≤ a A
  proper : ∀ A, a A ≠ 0 → Proper A
  laminar : ∀ A B, a A ≠ 0 → a B ≠ 0 → Compat A B

theorem aggregate_valid {n k : ℕ} (F : Fin k → Mask n) (hF : IsHierarchy F)
    (w : Fin k → K) (hw : ∀ b, 0 ≤ w b) : ValidCoefficients (aggregate F w) := by
  constructor
  · intro A
    apply finSum_nonnegative
    intro b
    by_cases h : F b = A
    · rw [if_pos h]; exact hw b
    · rw [if_neg h]
  · intro A hA
    obtain ⟨b, hb⟩ := aggregate_nonzero_has_index F w hA
    rw [← hb]
    exact hF.1 b
  · intro A B hA hB
    obtain ⟨a, ha⟩ := aggregate_nonzero_has_index F w hA
    obtain ⟨b, hb⟩ := aggregate_nonzero_has_index F w hB
    rw [← ha, ← hb]
    exact hF.2 a b

end Ordered

section OrderedBridge

variable {K : Type*} [CommRing K] [LinearOrder K] [IsOrderedRing K]

/-- Every actual ultrametric has valid fixed-mask coefficients. -/
theorem every_ultrametric_has_valid_coefficients {n : ℕ}
    (d : Fin n → Fin n → K) (hd : IsUltrametric d) :
    ∃ a : Mask n → K, ValidCoefficients a ∧
      d = coefficientPoint (height d (full n)) a := by
  obtain ⟨w, hw, hdw⟩ := every_ultrametric_has_nonnegative_cluster_drops d hd
  refine ⟨aggregate (inputHierarchy d) w,
    aggregate_valid _ (inputHierarchy_isHierarchy hd) w hw, ?_⟩
  rw [coefficientPoint_aggregate]
  exact hdw

end OrderedBridge
end PHI1ACFree.ClusterHeights
