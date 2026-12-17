module

public import PHI1ACFree.AtomMarginals

@[expose] public section

namespace PHI1ACFree.TreeAtoms
open MaskAlgebra

def DisjointMasks {n : ℕ} (A B : Mask n) : Prop :=
  ∀ i, ¬ (bit A i = true ∧ bit B i = true)

theorem disjoint_not_joint {n : ℕ} {A B : Mask n} (h : DisjointMasks A B) (ω : Atom n) :
    ¬ (Accepts A ω ∧ Accepts B ω) := by
  rcases ω with ⟨i, U | k⟩ <;> rintro ⟨ha, hb⟩ <;> exact h i ⟨ha.1, hb.1⟩

theorem two_choose_two (a : ℕ) : a * (a-1) = 2 * a.choose 2 := by
  cases a with
  | zero => rfl
  | succ a =>
    have h := Nat.add_one_mul_choose_eq a 1
    simpa only [Nat.choose_one_right, Nat.add_sub_cancel, Nat.mul_comm] using h

section Algebra
variable {K : Type*} [CommRing K]

theorem atomSum_neg {n : ℕ} (f : Atom n → K) :
    atomSum (fun ω => -f ω) = -atomSum f := by
  simpa only [neg_one_mul] using atomSum_mul_left (-1 : K) f

theorem atomSum_sub {n : ℕ} (f g : Atom n → K) :
    atomSum (fun ω => f ω - g ω) = atomSum f - atomSum g := by
  simp only [sub_eq_add_neg, atomSum_add, atomSum_neg]

theorem marginal_choose_formula {n : ℕ} (A : Mask n) (ha : 0 < card A) :
    (marginal A : K) = (2 : K) * ((card A).choose 2 : K) * (2 : K)^(n-1) := by
  rw [marginal_formula A ha]
  have he := congrArg (fun v : ℕ => (v : K)) (two_choose_two (card A))
  simp only [Nat.cast_mul, Nat.cast_ofNat] at he
  rw [he]

theorem totalWeight_choose_formula (n : ℕ) (hn : 0 < n) :
    (totalWeight n : K) = (2 : K) * (n.choose 2 : K) * (2 : K)^(n-1) := by
  rw [totalWeight_formula n hn]
  have he := congrArg (fun v : ℕ => (v : K)) (two_choose_two n)
  simp only [Nat.cast_mul, Nat.cast_ofNat] at he
  rw [he]

def jointMarginal {n : ℕ} (A B : Mask n) : K :=
  atomSum (fun ω => if Accepts A ω ∧ Accepts B ω then (weight ω : K) else 0)

theorem jointMarginal_nested {n : ℕ} {A B : Mask n} (h : Below A B) :
    (jointMarginal A B : K) = marginal A := by
  unfold jointMarginal marginal
  apply congrArg atomSum
  funext ω
  by_cases ha : Accepts A ω
  · rw [if_pos ⟨ha, accepts_mono h ω ha⟩, if_pos ha]
  · rw [if_neg (fun hh => ha hh.1), if_neg ha]

theorem jointMarginal_disjoint {n : ℕ} {A B : Mask n} (h : DisjointMasks A B) :
    (jointMarginal A B : K) = 0 := by
  unfold jointMarginal
  have he : (fun ω : Atom n => if Accepts A ω ∧ Accepts B ω then (weight ω : K) else 0) =
      (fun _ => 0) := funext (fun ω => if_neg (disjoint_not_joint h ω))
  rw [he, atomSum_zero]

theorem gram_covariance_identity {n : ℕ} (A B : Mask n) :
    (gram A B : K) = (n.choose 2 : K) * (n.choose 2 : K) * jointMarginal A B
      - (n.choose 2 : K) * ((card B).choose 2 : K) * marginal A
      - (n.choose 2 : K) * ((card A).choose 2 : K) * marginal B
      + ((card A).choose 2 : K) * ((card B).choose 2 : K) * totalWeight n := by
  unfold gram
  have he : (fun ω : Atom n => (weight ω : K) * (feature A ω * feature B ω)) =
      (fun ω => (n.choose 2 : K) * (n.choose 2 : K) *
          (if Accepts A ω ∧ Accepts B ω then (weight ω : K) else 0)
        - (n.choose 2 : K) * ((card B).choose 2 : K) *
          (if Accepts A ω then (weight ω : K) else 0)
        - (n.choose 2 : K) * ((card A).choose 2 : K) *
          (if Accepts B ω then (weight ω : K) else 0)
        + ((card A).choose 2 : K) * ((card B).choose 2 : K) * (weight ω : K)) := by
    funext ω
    unfold feature
    by_cases ha : Accepts A ω <;> by_cases hb : Accepts B ω <;>
      simp only [ha, hb, true_and, false_and, and_false, ↓reduceIte] <;> ring
  rw [he, atomSum_add, atomSum_sub, atomSum_sub]
  simp only [atomSum_mul_left, jointMarginal, marginal, totalWeight]

theorem gram_nested {n : ℕ} {A B : Mask n} (hn : 0 < n)
    (ha : 0 < card A) (hb : 0 < card B) (h : Below A B) :
    (gram A B : K) = (2 : K)^(n-1) * 2 * (n.choose 2 : K) *
      ((n.choose 2 : K) * ((card A).choose 2 : K) -
        ((card A).choose 2 : K) * ((card B).choose 2 : K)) := by
  rw [gram_covariance_identity, jointMarginal_nested h,
    marginal_choose_formula A ha, marginal_choose_formula B hb, totalWeight_choose_formula n hn]
  ring

theorem gram_disjoint {n : ℕ} {A B : Mask n} (hn : 0 < n)
    (ha : 0 < card A) (hb : 0 < card B) (h : DisjointMasks A B) :
    (gram A B : K) = (2 : K)^(n-1) * 2 * (n.choose 2 : K) *
      (- ((card A).choose 2 : K) * ((card B).choose 2 : K)) := by
  rw [gram_covariance_identity, jointMarginal_disjoint h,
    marginal_choose_formula A ha, marginal_choose_formula B hb, totalWeight_choose_formula n hn]
  ring

end Algebra
end PHI1ACFree.TreeAtoms
