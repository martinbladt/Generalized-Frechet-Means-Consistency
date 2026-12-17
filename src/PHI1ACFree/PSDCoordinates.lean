module

public import PHI1ACFree.PSDGram

@[expose] public section

/-! # Finite coordinate factorization by Schur induction

Only existential square-root/reciprocal witnesses of individual positive
scalars are used. No field inverse operation, global comparison procedure,
orthonormal basis theorem, or choice function is needed.
-/

namespace PHI1ACFree.PSDCoordinates

open PHI1Choice.FiniteGram
open PHI1Equivariance.PermutationRepresentation
open PHI1ACFree.PSDGram

variable {K : Type*} [CommRing K]

theorem form_combine_left {r m : ℕ} (M : Fin r → Fin r → K)
    (v : Fin m → Fin r → K) (a : Fin m → K) (b : Fin r → K) :
    form M (combine v a) b = dot a (fun i => form M (v i) b) := by
  rw [form_nested, dot_combine_left]
  apply congrArg (dot a)
  funext i
  exact (form_nested M (v i) b).symm

theorem form_combine_right {r m : ℕ} (M : Fin r → Fin r → K) (hM : Symmetric M)
    (v : Fin m → Fin r → K) (a : Fin m → K) (b : Fin r → K) :
    form M b (combine v a) = dot a (fun i => form M b (v i)) := by
  rw [form_symmetric M hM, form_combine_left]
  apply congrArg (dot a)
  funext i
  exact form_symmetric M hM _ _

def pullback {r m : ℕ} (M : Fin r → Fin r → K) (v : Fin m → Fin r → K) :
    Fin m → Fin m → K := fun i j => form M (v i) (v j)

theorem pullback_symmetric {r m : ℕ} (M : Fin r → Fin r → K)
    (hM : Symmetric M) (v : Fin m → Fin r → K) : Symmetric (pullback M v) :=
  fun _ _ => form_symmetric M hM _ _

theorem form_pullback {r m : ℕ} (M : Fin r → Fin r → K) (hM : Symmetric M)
    (v : Fin m → Fin r → K) (a b : Fin m → K) :
    form (pullback M v) a b = form M (combine v a) (combine v b) := by
  rw [form_nested, form_combine_left]
  apply congrArg (dot a)
  funext i
  rw [form_combine_right M hM]
  exact dot_comm _ _

theorem pullback_positiveSemidefinite [LE K] {r m : ℕ}
    (M : Fin r → Fin r → K) (hM : PositiveSemidefinite M)
    (v : Fin m → Fin r → K) : PositiveSemidefinite (pullback M v) := by
  refine ⟨pullback_symmetric M hM.1 v, fun a => ?_⟩
  rw [form_pullback M hM.1]
  exact hM.2 _

def schurVectors {r : ℕ} (M : Fin (r+1) → Fin (r+1) → K) (t : K) :
    Fin r → Fin (r+1) → K :=
  fun i => unitCoefficient i.succ - scale (t*t*M 0 i.succ) (unitCoefficient 0)

theorem reciprocal_square_identity {a s t : K} (hs : s*s=a) (ht : t*s=1) :
    t*t*a = 1 := by
  calc
    t*t*a = (t*s)*(t*s) := by rw [← hs]; ring
    _ = 1 := by rw [ht, one_mul]

theorem schur_entry {r : ℕ} (M : Fin (r+1) → Fin (r+1) → K)
    (hM : Symmetric M) (s t : K) (hs : s*s=M 0 0) (ht : t*s=1)
    (i j : Fin r) :
    pullback M (schurVectors M t) i j = M i.succ j.succ -
      (t*M 0 i.succ)*(t*M 0 j.succ) := by
  have hid := reciprocal_square_identity hs ht
  unfold pullback schurVectors
  rw [form_sub_left, form_sub_right M hM, form_sub_right M hM,
    form_scale_left, form_scale_right M hM, form_scale_left,
    form_scale_right M hM, form_unit, form_unit, form_unit, form_unit,
    hM i.succ 0]
  calc
    _ = M i.succ j.succ - (t*M 0 i.succ)*(t*M 0 j.succ) +
      (t*t*M 0 0-1)*(t*M 0 i.succ)*(t*M 0 j.succ) := by ring
    _ = _ := by rw [hid, sub_self, zero_mul, zero_mul, add_zero]

section Ordered

variable [PartialOrder K] [IsOrderedRing K]

/-- Every PSD matrix over the stated concrete scalar interface has an actual
finite coordinate Gram factor. All witness choices are finite and remain
inside a proposition. -/
theorem exists_gram_factor
    (zero_cases : ∀ x : K, x = 0 ∨ x ≠ 0)
    (square_positive : ∀ x : K, x ≠ 0 → 0 < x*x)
    (product_positive : ∀ x y : K, 0 < x → 0 < y → 0 < x*y)
    (positive_root_inverse : ∀ a : K, 0 < a → ∃ s t : K, s*s=a ∧ t*s=1)
    {r : ℕ} (M : Fin r → Fin r → K) (hM : PositiveSemidefinite M) :
    ∃ v : Fin r → Fin r → K, ∀ i j, gram v i j = M i j := by
  induction r with
  | zero => exact ⟨fun i => Fin.elim0 i, fun i => Fin.elim0 i⟩
  | succ r ih =>
    have ha : 0 ≤ M 0 0 := by
      have h := hM.2 (unitCoefficient 0)
      rw [form_unit] at h
      exact h
    rcases zero_cases (M 0 0) with hzero | hnonzero
    · have hz : ∀ j, M 0 j = 0 := by
        intro j
        have h := form_eq_zero_of_quadratic_zero_of_zero_cases zero_cases
          square_positive product_positive M hM (unitCoefficient 0) (unitCoefficient j)
          ((form_unit M 0 0).trans hzero)
        rwa [form_unit] at h
      let u : Fin r → Fin (r+1) → K := fun i => unitCoefficient i.succ
      have hu : ∀ i j, pullback M u i j = M i.succ j.succ := fun i j => form_unit M _ _
      obtain ⟨w, hw⟩ := ih (pullback M u) (pullback_positiveSemidefinite M hM u)
      let v : Fin (r+1) → Fin (r+1) → K :=
        Fin.cases 0 (fun i => Fin.cases 0 (w i))
      refine ⟨v, ?_⟩
      intro i j
      refine Fin.cases ?_ (fun i => ?_) i
      · change dot 0 (v j) = M 0 j
        rw [dot_zero_left, hz]
      · refine Fin.cases ?_ (fun j => ?_) j
        · change dot (Fin.cases 0 (w i)) 0 = M i.succ 0
          rw [dot_comm, dot_zero_left, hM.1 i.succ 0, hz]
        · change (0:K)*0 + dot (w i) (w j) = M i.succ j.succ
          rw [zero_mul, zero_add]
          exact (hw i j).trans (hu i j)
    · have hpos : 0 < M 0 0 := lt_of_le_of_ne ha (Ne.symm hnonzero)
      obtain ⟨s, t, hs, ht⟩ := positive_root_inverse (M 0 0) hpos
      obtain ⟨w, hw⟩ := ih (pullback M (schurVectors M t))
        (pullback_positiveSemidefinite M hM (schurVectors M t))
      let v : Fin (r+1) → Fin (r+1) → K :=
        Fin.cases (Fin.cases s 0) (fun i => Fin.cases (t*M 0 i.succ) (w i))
      have hts : s*t=1 := (mul_comm s t).trans ht
      refine ⟨v, ?_⟩
      intro i j
      refine Fin.cases ?_ (fun i => ?_) i
      · refine Fin.cases ?_ (fun j => ?_) j
        · change s*s + dot (0 : Fin r → K) 0 = M 0 0
          rw [dot_zero_left, add_zero, hs]
        · change s*(t*M 0 j.succ) + dot (0 : Fin r → K) (w j) = M 0 j.succ
          rw [dot_zero_left, add_zero, ← mul_assoc, hts, one_mul]
      · refine Fin.cases ?_ (fun j => ?_) j
        · change (t*M 0 i.succ)*s + dot (w i) (0 : Fin r → K) = M i.succ 0
          rw [dot_comm, dot_zero_left, add_zero, hM.1 i.succ 0]
          calc
            _ = (t*s)*M 0 i.succ := by ring
            _ = _ := by rw [ht, one_mul]
        · change (t*M 0 i.succ)*(t*M 0 j.succ) + dot (w i) (w j) = M i.succ j.succ
          change (t*M 0 i.succ)*(t*M 0 j.succ) + gram w i j = M i.succ j.succ
          rw [hw, schur_entry M hM.1 s t hs ht]
          ring

end Ordered
end PHI1ACFree.PSDCoordinates
