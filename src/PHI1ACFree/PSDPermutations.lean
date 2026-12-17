module

public import PHI1ACFree.PSDQuotient

@[expose] public section

/-! # Canonical symmetries of a matrix-kernel realization

Every permutation stabilizing a symmetric matrix induces exactly one
pairing-preserving map with the prescribed generator images. The action is
coherent and needs only ring arithmetic: positivity is irrelevant here.
-/

namespace PHI1ACFree.PSDPermutations

open PHI1Choice.FiniteGram
open PHI1Equivariance.PermutationAction
open PHI1Equivariance.PermutationRepresentation
open PHI1ACFree.PSDGram
open PHI1ACFree.PSDQuotient

variable {K : Type*} [CommRing K] {r : ℕ}

def Invariant (M : Fin r → Fin r → K) (σ : Equiv.Perm (Fin r)) : Prop :=
  ∀ i j, M (σ i) (σ j) = M i j

theorem inverse_invariant (M : Fin r → Fin r → K) (σ : Equiv.Perm (Fin r))
    (h : Invariant M σ) : Invariant M σ.symm := by
  intro i j
  have hh := h (σ.symm i) (σ.symm j)
  rw [σ.apply_symm_apply, σ.apply_symm_apply] at hh
  exact hh.symm

theorem combine_matrix_permute (M : Fin r → Fin r → K)
    (σ : Equiv.Perm (Fin r)) (h : Invariant M σ) (a : Fin r → K) :
    combine M (permute σ a) = permute σ (combine M a) := by
  rw [combine_permute]
  funext j
  change combine (fun i => M (σ i)) a j = combine M a (σ.symm j)
  rw [combine_apply, combine_apply]
  apply congrArg (dot a)
  funext i
  have hh := h i (σ.symm j)
  rw [σ.apply_symm_apply] at hh
  exact hh

theorem dot_permute (σ : Equiv.Perm (Fin r)) (a b : Fin r → K) :
    dot (permute σ a) (permute σ b) = dot a b := by
  let v : Fin r → Fin 1 → K := fun i _ => permute σ b i
  have h := congrFun (combine_permute v σ a) (0 : Fin 1)
  rw [combine_apply, combine_apply] at h
  change dot (permute σ a) (permute σ b) = dot a (fun i => b (σ.symm (σ i))) at h
  simpa only [σ.symm_apply_apply] using h

theorem form_permute (M : Fin r → Fin r → K) (σ : Equiv.Perm (Fin r))
    (h : Invariant M σ) (a b : Fin r → K) :
    form M (permute σ a) (permute σ b) = form M a b := by
  unfold form
  rw [combine_matrix_permute M σ h, dot_permute]

def action (M : Fin r → Fin r → K) (σ : Equiv.Perm (Fin r))
    (h : Invariant M σ) : Space M → Space M :=
  Quotient.lift (fun a => point M (permute σ a)) (by
    intro a b hab
    apply Quotient.sound
    change combine M (permute σ a) = combine M (permute σ b)
    rw [combine_matrix_permute M σ h, combine_matrix_permute M σ h, hab])

theorem action_point (M : Fin r → Fin r → K) (σ : Equiv.Perm (Fin r))
    (h : Invariant M σ) (a : Fin r → K) :
    action M σ h (point M a) = point M (permute σ a) := rfl

def permutationEquiv (M : Fin r → Fin r → K) (σ : Equiv.Perm (Fin r))
    (h : Invariant M σ) : Space M ≃ Space M where
  toFun := action M σ h
  invFun := action M σ.symm (inverse_invariant M σ h)
  left_inv := by
    intro x
    refine Quotient.inductionOn x ?_
    intro a
    change point M (permute σ.symm (permute σ a)) = point M a
    apply congrArg (point M)
    funext i
    exact congrArg a (σ.symm_apply_apply i)
  right_inv := by
    intro x
    refine Quotient.inductionOn x ?_
    intro a
    change point M (permute σ (permute σ.symm a)) = point M a
    apply congrArg (point M)
    funext i
    exact congrArg a (σ.apply_symm_apply i)

theorem action_pairing (M : Fin r → Fin r → K) (hM : Symmetric M)
    (σ : Equiv.Perm (Fin r)) (h : Invariant M σ) (x y : Space M) :
    pairing M hM (action M σ h x) (action M σ h y) = pairing M hM x y := by
  refine Quotient.inductionOn₂ x y ?_
  exact form_permute M σ h

theorem action_basisPoint (M : Fin r → Fin r → K) (σ : Equiv.Perm (Fin r))
    (h : Invariant M σ) (i : Fin r) :
    action M σ h (basisPoint M i) = basisPoint M (σ i) := by
  change point M (permute σ (unitCoefficient i)) = point M (unitCoefficient (σ i))
  rw [permute_unit]

theorem invariant_of_generator_map (M : Fin r → Fin r → K) (hM : Symmetric M)
    (σ : Equiv.Perm (Fin r)) (R : Space M → Space M)
    (hinner : ∀ x y, pairing M hM (R x) (R y) = pairing M hM x y)
    (hgen : ∀ i, R (basisPoint M i) = basisPoint M (σ i)) : Invariant M σ := by
  intro i j
  have h := hinner (basisPoint M i) (basisPoint M j)
  rw [hgen, hgen, pairing_basisPoints, pairing_basisPoints] at h
  exact h

theorem action_unique (M : Fin r → Fin r → K) (hM : Symmetric M)
    (σ : Equiv.Perm (Fin r)) (h : Invariant M σ) (R : Space M → Space M)
    (hinner : ∀ x y, pairing M hM (R x) (R y) = pairing M hM x y)
    (hgen : ∀ i, R (basisPoint M i) = basisPoint M (σ i)) : R = action M σ h := by
  funext x
  apply points_separated_by_basis M hM
  intro i
  have hR := hinner x (basisPoint M (σ.symm i))
  have hA := action_pairing M hM σ h x (basisPoint M (σ.symm i))
  rw [hgen, σ.apply_symm_apply] at hR
  rw [action_basisPoint, σ.apply_symm_apply] at hA
  exact hR.trans hA.symm

/-- The exact matrix stabilizer is exactly the realizable generator-permutation group. -/
theorem permutation_realizable_iff (M : Fin r → Fin r → K) (hM : Symmetric M)
    (σ : Equiv.Perm (Fin r)) :
    (∃ R : Space M ≃ Space M,
      (∀ x y, pairing M hM (R x) (R y) = pairing M hM x y) ∧
      ∀ i, R (basisPoint M i) = basisPoint M (σ i)) ↔ Invariant M σ := by
  constructor
  · rintro ⟨R, hinner, hgen⟩
    exact invariant_of_generator_map M hM σ R hinner hgen
  · intro h
    exact ⟨permutationEquiv M σ h, action_pairing M hM σ h, action_basisPoint M σ h⟩

theorem action_identity (M : Fin r → Fin r → K) (x : Space M) :
    action M (Equiv.refl _) (fun _ _ => rfl) x = x := by
  refine Quotient.inductionOn x ?_
  intro a
  rfl

theorem action_composition (M : Fin r → Fin r → K)
    (σ τ : Equiv.Perm (Fin r)) (hσ : Invariant M σ) (hτ : Invariant M τ)
    (x : Space M) :
    action M (τ.trans σ) (fun i j => (hσ (τ i) (τ j)).trans (hτ i j)) x =
      action M σ hσ (action M τ hτ x) := by
  refine Quotient.inductionOn x ?_
  intro a
  rfl

end PHI1ACFree.PSDPermutations
