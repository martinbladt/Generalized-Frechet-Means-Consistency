module

public import PHI1ACFree.MaskStructure
public import PHI1ACFree.FiniteOrder
public import Mathlib.Data.Nat.Choose.Basic

@[expose] public section

/-! # The actual rooted principal and threshold atom system

Invalid principal/threshold indices have weight zero. Every valid principal
atom has integer weight one, and the threshold weights are the stated powers
of two. This permits a completely fixed, explicitly summed index carrier. -/

namespace PHI1ACFree.TreeAtoms

open MaskAlgebra

abbrev Atom (n : ℕ) := Fin n × (Mask n ⊕ Fin n)

def principal {n : ℕ} (i : Fin n) (U : Mask n) : Atom n := (i, Sum.inl U)
def threshold {n : ℕ} (i k : Fin n) : Atom n := (i, Sum.inr k)

def weight {n : ℕ} (ω : Atom n) : ℕ :=
  match ω.2 with
  | Sum.inl U => if bit U ω.1 = false ∧ 0 < card U then 1 else 0
  | Sum.inr k => if 0 < k.val then 2^(n-1) - 2^(k.val-1) else 0

def Accepts {n : ℕ} (A : Mask n) (ω : Atom n) : Prop :=
  match ω.2 with
  | Sum.inl U => bit A ω.1 = true ∧ Below U A
  | Sum.inr k => bit A ω.1 = true ∧ k.val < card A

instance acceptsDecidable {n : ℕ} (A : Mask n) (ω : Atom n) : Decidable (Accepts A ω) := by
  rcases ω with ⟨i, U | k⟩
  · exact inferInstanceAs (Decidable (_ ∧ _))
  · exact inferInstanceAs (Decidable (_ ∧ _))

def atomSum {K : Type*} [CommRing K] {n : ℕ} (f : Atom n → K) : K :=
  finSum (fun i => sum (fun U => f (principal i U)) + finSum (fun k => f (threshold i k)))

theorem principal_weight_one {n : ℕ} (B : Mask n) (i : Fin n)
    (hi : bit B i = true) (hc : 2 ≤ card B) : weight (principal i (erase B i)) = 1 := by
  have he := card_erase_add_one B i hi
  have hp : 0 < card (erase B i) := by omega
  simp only [weight, principal, bit_erase_same, hp, and_self, ↓reduceIte]

theorem full_principal_weight_one {n : ℕ} (hn : 2 ≤ n) (i : Fin n) :
    weight (principal i (erase (full n) i)) = 1 :=
  principal_weight_one (full n) i (bit_full i) (by simpa only [card_full] using hn)

theorem accepts_principal_iff {n : ℕ} (B A : Mask n) (i : Fin n)
    (hi : bit B i = true) : Accepts A (principal i (erase B i)) ↔ Below B A :=
  root_and_erased_below_iff B A i hi

theorem proper_not_accepts_full {n : ℕ} {A : Mask n} (hA : Proper A) (i : Fin n) :
    ¬ Accepts A (principal i (erase (full n) i)) := by
  intro h
  exact proper_not_full_below hA ((accepts_principal_iff (full n) A i (bit_full i)).mp h)

section Algebra

variable {K : Type*} [CommRing K]

theorem atomSum_zero (n : ℕ) : atomSum (fun _ : Atom n => (0 : K)) = 0 := by
  simp only [atomSum, sum_zero, finSum_zero, zero_add]

theorem atomSum_add {n : ℕ} (f g : Atom n → K) :
    atomSum (fun ω => f ω + g ω) = atomSum f + atomSum g := by
  unfold atomSum
  simp only [sum_add, finSum_add]
  ring

theorem atomSum_mul_left {n : ℕ} (a : K) (f : Atom n → K) :
    atomSum (fun ω => a * f ω) = a * atomSum f := by
  unfold atomSum
  simp only [sum_mul_left, finSum_mul_left, ← mul_add]

theorem atomSum_mul_right {n : ℕ} (f : Atom n → K) (a : K) :
    atomSum (fun ω => f ω * a) = atomSum f * a := by
  unfold atomSum
  simp only [sum_mul_right, finSum_mul_right, ← add_mul]

theorem atomSum_sum_swap {n m : ℕ} (f : Atom n → Mask m → K) :
    atomSum (fun ω => sum (f ω)) = sum (fun A => atomSum (fun ω => f ω A)) := by
  unfold atomSum
  calc
    _ = finSum (fun i => sum (fun A => sum (fun U => f (principal i U) A) +
        finSum (fun k => f (threshold i k) A))) := by
      apply congrArg finSum
      funext i
      rw [sum_swap (fun U A => f (principal i U) A),
        finSum_sum_swap (fun k A => f (threshold i k) A), sum_add]
    _ = _ := finSum_sum_swap _

/-- Integer centered indicator. The probabilistic normalization is not needed
for this finite algebraic stage. -/
def feature {n : ℕ} (A : Mask n) (ω : Atom n) : K :=
  (n.choose 2 : K) * (if Accepts A ω then 1 else 0) - (card A).choose 2

def ProperSupport {n : ℕ} (a : Mask n → K) : Prop := ∀ A, ¬ Proper A → a A = 0

def linearValue {n : ℕ} (a : Mask n → K) (ω : Atom n) : K :=
  sum (fun A => a A * feature A ω)

def acceptedSum {n : ℕ} (a : Mask n → K) (ω : Atom n) : K :=
  sum (fun A => if Accepts A ω then a A else 0)

def mass {n : ℕ} (a : Mask n → K) : K := sum (fun A => a A * ((card A).choose 2 : K))

theorem linearValue_eq {n : ℕ} (a : Mask n → K) (ω : Atom n) :
    linearValue a ω = (n.choose 2 : K) * acceptedSum a ω - mass a := by
  unfold linearValue acceptedSum mass
  have he : (fun A => a A * feature A ω) =
      (fun A => (n.choose 2 : K) * (if Accepts A ω then a A else 0) -
        a A * ((card A).choose 2 : K)) := by
    funext A
    unfold feature
    split_ifs <;> ring
  rw [he, sum_sub, sum_mul_left]

theorem acceptedSum_full {n : ℕ} (a : Mask n → K) (ha : ProperSupport a) (i : Fin n) :
    acceptedSum a (principal i (erase (full n) i)) = 0 := by
  apply sum_eq_zero
  intro A
  by_cases hA : Proper A
  · exact if_neg (proper_not_accepts_full hA i)
  · simp only [ha A hA, ite_self]

theorem acceptedSum_principal {n : ℕ} (a : Mask n → K) (B : Mask n) (i : Fin n)
    (hi : bit B i = true) : acceptedSum a (principal i (erase B i)) = zeta a B := by
  unfold acceptedSum zeta
  apply congrArg sum
  funext A
  by_cases h : Below B A
  · rw [if_pos ((accepts_principal_iff B A i hi).mpr h), if_pos h]
  · rw [if_neg (fun hh => h ((accepts_principal_iff B A i hi).mp hh)), if_neg h]

def energy {n : ℕ} (a : Mask n → K) : K :=
  atomSum (fun ω => (weight ω : K) * (linearValue a ω * linearValue a ω))

/-- The integer weighted Gram matrix of the concrete atom features. -/
def gram {n : ℕ} (A B : Mask n) : K :=
  atomSum (fun ω => (weight ω : K) * (feature A ω * feature B ω))

def quadratic {n : ℕ} (M : Mask n → Mask n → K) (a : Mask n → K) : K :=
  sum (fun A => a A * sum (fun B => a B * M A B))

theorem gram_symmetric {n : ℕ} (A B : Mask n) : (gram A B : K) = gram B A := by
  unfold gram
  apply congrArg atomSum
  funext ω
  rw [mul_comm (feature A ω) (feature B ω)]

theorem quadratic_gram_eq_energy {n : ℕ} (a : Mask n → K) : quadratic gram a = energy a := by
  unfold quadratic gram energy linearValue
  simp only [← atomSum_mul_left, ← atomSum_sum_swap]
  apply congrArg atomSum
  funext ω
  calc
    _ = sum (fun A => sum (fun B => (weight ω : K) *
        ((a A * feature A ω) * (a B * feature B ω)))) := by
      apply congrArg sum
      funext A
      rw [← sum_mul_left]
      apply congrArg sum
      funext B
      ring
    _ = _ := by simp only [sum_mul_left, sum_mul_right]

end Algebra

section Positivity

variable {K : Type*} [CommRing K] [LinearOrder K] [IsStrictOrderedRing K]
local instance : IsOrderedRing K := explicitOrderedRing

theorem atomSum_nonneg {n : ℕ} (f : Atom n → K) (h : ∀ ω, 0 ≤ f ω) : 0 ≤ atomSum f := by
  apply finSum_nonneg
  intro i
  exact add_nonneg (sum_nonneg _ (fun U => h (principal i U)))
    (finSum_nonneg _ (fun k => h (threshold i k)))

theorem zero_terms_of_atomSum_zero {n : ℕ} (f : Atom n → K)
    (h : ∀ ω, 0 ≤ f ω) (hz : atomSum f = 0) : ∀ ω, f ω = 0 := by
  have hr := zero_terms_of_finSum_zero
    (fun i => sum (fun U => f (principal i U)) + finSum (fun k => f (threshold i k)))
    (fun i => add_nonneg (sum_nonneg _ (fun U => h (principal i U)))
      (finSum_nonneg _ (fun k => h (threshold i k)))) hz
  rintro ⟨i, U | k⟩
  · have ht := finSum_nonneg _ (fun k => h (threshold i k))
    have hs := sum_nonneg _ (fun U => h (principal i U))
    have hs0 : sum (fun U => f (principal i U)) = 0 := le_antisymm
      ((le_add_of_nonneg_right ht).trans (le_of_eq (hr i))) hs
    exact zero_terms_of_sum_zero _ (fun U => h (principal i U)) hs0 U
  · have ht := finSum_nonneg _ (fun k => h (threshold i k))
    have hs := sum_nonneg _ (fun U => h (principal i U))
    have ht0 : finSum (fun k => f (threshold i k)) = 0 := le_antisymm
      ((le_add_of_nonneg_left hs).trans (le_of_eq (hr i))) ht
    exact zero_terms_of_finSum_zero _ (fun k => h (threshold i k)) ht0 k

theorem energy_nonneg {n : ℕ} (a : Mask n → K) : 0 ≤ energy a :=
  atomSum_nonneg _ (fun ω => weighted_square_nonneg (weight ω) (linearValue a ω))

theorem linearValue_zero_of_energy_zero {n : ℕ} (a : Mask n → K) (hz : energy a = 0)
    (ω : Atom n) (hw : 0 < weight ω) : linearValue a ω = 0 := by
  have hterm := zero_terms_of_atomSum_zero _
    (fun ω => weighted_square_nonneg (weight ω) (linearValue a ω)) hz ω
  exact zero_of_weighted_square_zero hw _ hterm

/-- Actual all-n independence of the centered atom features on proper
clusters. Positivity/independence is proved, not supplied as a hypothesis. -/
theorem zero_of_energy_zero {n : ℕ} (hn : 2 ≤ n) (a : Mask n → K)
    (ha : ProperSupport a) (hz : energy a = 0) : a = 0 := by
  let i : Fin n := ⟨0, by omega⟩
  have hm : mass a = 0 := by
    have hzero := linearValue_zero_of_energy_zero a hz
      (principal i (erase (full n) i)) (by rw [full_principal_weight_one hn i]; exact Nat.zero_lt_one)
    rw [linearValue_eq, acceptedSum_full a ha i, mul_zero, zero_sub] at hzero
    exact neg_eq_zero.mp hzero
  have hN : (0 : K) < (n.choose 2 : K) := nat_cast_pos_explicit (Nat.choose_pos hn)
  apply funext
  apply zero_of_conditional_zeta
  intro B
  by_cases hB : Proper B
  · right
    obtain ⟨j, hj⟩ := exists_bit_of_card_pos B (by have := hB.1; omega)
    have hzero := linearValue_zero_of_energy_zero a hz (principal j (erase B j))
      (by rw [principal_weight_one B j hj hB.1]; exact Nat.zero_lt_one)
    rw [linearValue_eq, acceptedSum_principal a B j hj, hm, sub_zero] at hzero
    exact zero_of_pos_mul hN hzero
  · exact Or.inl (ha B hB)

theorem energy_pos {n : ℕ} (hn : 2 ≤ n) (a : Mask n → K)
    (ha : ProperSupport a) (hne : a ≠ 0) : 0 < energy a := by
  apply lt_of_le_of_ne (energy_nonneg a)
  intro he
  exact hne (zero_of_energy_zero hn a ha he.symm)

/-- Positive definiteness of the concrete integer Gram matrix restricted to
the actual proper non-singleton Boolean subsets, for every leaf number. -/
theorem gram_positive_on_proper_support {n : ℕ} (hn : 2 ≤ n) (a : Mask n → K)
    (ha : ProperSupport a) (hne : a ≠ 0) : 0 < quadratic gram a := by
  rw [quadratic_gram_eq_energy]
  exact energy_pos hn a ha hne

end Positivity
end PHI1ACFree.TreeAtoms
