module

public import PHI1Choice.FiniteGram

@[expose] public section

/-! # Explicit Boolean subsets and their finite sums

The subset carrier and its enumeration are both recursive. There is no
`Fintype` conversion, finite-set image, or chosen representative. -/

namespace PHI1ACFree.MaskAlgebra

def Mask : ℕ → Type
  | 0 => PUnit
  | n + 1 => Bool × Mask n

def empty : (n : ℕ) → Mask n
  | 0 => PUnit.unit
  | n + 1 => (false, empty n)

def full : (n : ℕ) → Mask n
  | 0 => PUnit.unit
  | n + 1 => (true, full n)

def card : {n : ℕ} → Mask n → ℕ
  | 0, _ => 0
  | _ + 1, A => (if A.1 then 1 else 0) + card A.2

def Below : {n : ℕ} → Mask n → Mask n → Prop
  | 0, _, _ => True
  | _ + 1, A, B => (A.1 = true → B.1 = true) ∧ Below A.2 B.2

instance belowDecidable : {n : ℕ} → (A B : Mask n) → Decidable (Below A B)
  | 0, _, _ => isTrue trivial
  | _ + 1, A, B =>
    letI := belowDecidable A.2 B.2
    inferInstanceAs (Decidable ((_ → _) ∧ _))

def Proper {n : ℕ} (A : Mask n) : Prop := 2 ≤ card A ∧ card A < n

instance properDecidable {n : ℕ} (A : Mask n) : Decidable (Proper A) :=
  inferInstanceAs (Decidable (_ ∧ _))

def bit : {n : ℕ} → Mask n → Fin n → Bool
  | 0, _, i => Fin.elim0 i
  | _ + 1, A, i => Fin.cases A.1 (fun j => bit A.2 j) i

def erase : {n : ℕ} → Mask n → Fin n → Mask n
  | 0, _, i => Fin.elim0 i
  | _ + 1, A, i => Fin.cases (false, A.2) (fun j => (A.1, erase A.2 j)) i

theorem below_refl {n : ℕ} (A : Mask n) : Below A A := by
  induction n with
  | zero => trivial
  | succ n ih => exact ⟨fun h => h, ih A.2⟩

theorem below_trans {n : ℕ} {A B C : Mask n} (h : Below A B) (g : Below B C) :
    Below A C := by
  induction n with
  | zero => trivial
  | succ n ih => exact ⟨fun ha => g.1 (h.1 ha), ih h.2 g.2⟩

theorem below_full {n : ℕ} (A : Mask n) : Below A (full n) := by
  induction n with
  | zero => trivial
  | succ n ih => exact ⟨fun _ => rfl, ih A.2⟩

theorem empty_below {n : ℕ} (A : Mask n) : Below (empty n) A := by
  induction n with
  | zero => trivial
  | succ n ih => exact ⟨fun h => Bool.noConfusion h, ih A.2⟩

theorem card_full (n : ℕ) : card (full n) = n := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [full, card, ↓reduceIte, ih]; omega

theorem card_empty (n : ℕ) : card (empty n) = 0 := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [empty, card, Bool.false_eq_true, ↓reduceIte, zero_add, ih]

theorem card_le {n : ℕ} (A : Mask n) : card A ≤ n := by
  induction n with
  | zero => exact le_refl 0
  | succ n ih =>
    rcases A with ⟨b, t⟩
    have ht := ih t
    cases b <;> simp only [card, Bool.false_eq_true, ↓reduceIte] <;> omega

theorem below_iff_bits {n : ℕ} (A B : Mask n) :
    Below A B ↔ ∀ i, bit A i = true → bit B i = true := by
  induction n with
  | zero => exact ⟨fun _ i => Fin.elim0 i, fun _ => trivial⟩
  | succ n ih =>
    constructor
    · intro h i
      refine Fin.cases h.1 (fun j => ?_) i
      exact (ih A.2 B.2).mp h.2 j
    · intro h
      exact ⟨h 0, (ih A.2 B.2).mpr (fun j => h j.succ)⟩

section Sums

variable {K : Type*} [CommRing K]

def sum : {n : ℕ} → (Mask n → K) → K
  | 0, f => f PUnit.unit
  | _ + 1, f => sum (fun A => f (false, A)) + sum (fun A => f (true, A))

def finSum : {n : ℕ} → (Fin n → K) → K
  | 0, _ => 0
  | _ + 1, f => f 0 + finSum (fun i => f i.succ)

theorem sum_zero (n : ℕ) : sum (fun _ : Mask n => (0 : K)) = 0 := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [sum, ih, zero_add]

theorem sum_eq_zero {n : ℕ} (f : Mask n → K) (h : ∀ A, f A = 0) : sum f = 0 := by
  have he : f = fun _ => 0 := funext h
  rw [he, sum_zero]

theorem sum_add {n : ℕ} (f g : Mask n → K) :
    sum (fun A => f A + g A) = sum f + sum g := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [sum, ih]; ring

theorem sum_sub {n : ℕ} (f g : Mask n → K) :
    sum (fun A => f A - g A) = sum f - sum g := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [sum, ih]; ring

theorem sum_mul_left {n : ℕ} (a : K) (f : Mask n → K) :
    sum (fun A => a * f A) = a * sum f := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [sum, ih]; ring

theorem sum_mul_right {n : ℕ} (f : Mask n → K) (a : K) :
    sum (fun A => f A * a) = sum f * a := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [sum, ih]; ring

theorem sum_swap {n m : ℕ} (f : Mask n → Mask m → K) :
    sum (fun A => sum (f A)) = sum (fun B => sum (fun A => f A B)) := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [sum, ih, sum_add]

theorem finSum_zero (n : ℕ) : finSum (fun _ : Fin n => (0 : K)) = 0 := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [finSum, ih, zero_add]

theorem finSum_add {n : ℕ} (f g : Fin n → K) :
    finSum (fun i => f i + g i) = finSum f + finSum g := by
  induction n with
  | zero => simp only [finSum, zero_add]
  | succ n ih => simp only [finSum, ih]; ring

theorem finSum_mul_left {n : ℕ} (a : K) (f : Fin n → K) :
    finSum (fun i => a * f i) = a * finSum f := by
  induction n with
  | zero => exact (mul_zero a).symm
  | succ n ih => simp only [finSum, ih]; ring

theorem finSum_mul_right {n : ℕ} (f : Fin n → K) (a : K) :
    finSum (fun i => f i * a) = finSum f * a := by
  induction n with
  | zero => exact (zero_mul a).symm
  | succ n ih => simp only [finSum, ih]; ring

theorem finSum_sum_swap {n m : ℕ} (f : Fin n → Mask m → K) :
    finSum (fun i => sum (f i)) = sum (fun A => finSum (fun i => f i A)) := by
  induction n with
  | zero => exact (sum_zero m).symm
  | succ n ih => simp only [finSum, ih, sum_add]

/-- The upper subset-incidence transform on the actual Boolean subsets. -/
def zeta {n : ℕ} (a : Mask n → K) (B : Mask n) : K :=
  sum (fun A => if Below B A then a A else 0)

theorem zeta_true {n : ℕ} (a : Mask (n+1) → K) (B : Mask n) :
    zeta a (true, B) = zeta (fun A => a (true, A)) B := by
  simp [zeta, sum, Below, sum_zero]

theorem zeta_false {n : ℕ} (a : Mask (n+1) → K) (B : Mask n) :
    zeta a (false, B) = zeta (fun A => a (false, A)) B + zeta (fun A => a (true, A)) B := by
  simp [zeta, sum, Below]

/-- Upper triangular incidence independence, also for any restricted support.
For each mask either its coefficient is already zero or its upper sum is zero.
No enumeration order, maximal coefficient, or basis is selected. -/
theorem zero_of_conditional_zeta {n : ℕ} (a : Mask n → K)
    (h : ∀ B, a B = 0 ∨ zeta a B = 0) : ∀ B, a B = 0 := by
  induction n with
  | zero =>
    intro B
    cases B
    rcases h PUnit.unit with hh | hh
    · exact hh
    · simpa only [zeta, sum, Below, belowDecidable, ↓reduceIte] using hh
  | succ n ih =>
    have ht : ∀ B, a (true, B) = 0 := ih (fun B => a (true, B)) (fun B => by
      rcases h (true, B) with hh | hh
      · exact Or.inl hh
      · exact Or.inr (by simpa only [zeta_true] using hh))
    have hz (B : Mask n) : zeta (fun A => a (true, A)) B = 0 := by
      apply sum_eq_zero
      intro A
      simp only [ht A, ite_self]
    have hf : ∀ B, a (false, B) = 0 := ih (fun B => a (false, B)) (fun B => by
      rcases h (false, B) with hh | hh
      · exact Or.inl hh
      · exact Or.inr (by simpa only [zeta_false, hz, add_zero] using hh))
    rintro ⟨b, B⟩
    cases b
    · exact hf B
    · exact ht B

end Sums
end PHI1ACFree.MaskAlgebra
