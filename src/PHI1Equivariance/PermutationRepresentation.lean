module

public import PHI1Equivariance.PermutationAction
public import Mathlib.Algebra.Group.Hom.Defs

@[expose] public section

/-! # Canonical finite permutation representations from Gram invariance

Every entrywise Gram-preserving permutation has a canonical inner-product
preserving equivalence on the finite coefficient quotient. The equivalence is
unique among all inner-product preserving maps with the prescribed generator
images. Explicit permutation actions therefore induce quotient actions.
-/

namespace PHI1Equivariance.PermutationRepresentation

open PHI1Choice.FiniteGram
open PHI1Equivariance.GramQuotient
open PHI1Equivariance.PermutationAction
open scoped BigOperators

/-- Literal identity and composition suffice for a permutation-valued
monoid homomorphism; unrelated power structures are not imported. -/
@[reducible] def permutationMulOne (I : Type*) : MulOne (Equiv.Perm I) where
  one := Equiv.refl I
  mul f g := g.trans f

attribute [local instance] permutationMulOne

variable {K : Type*} [CommRing K]
variable {r d : ℕ}

def unitCoefficient (i : Fin r) : Fin r → K := fun j => if j = i then 1 else 0

theorem combine_zero (v : Fin r → Fin d → K) : combine v 0 = 0 := by
  have h := combine_sub v (0 : Fin r → K) 0
  simpa only [sub_self] using h

theorem combine_unit (v : Fin r → Fin d → K) (i : Fin r) :
    combine v (unitCoefficient i) = v i := by
  induction r with
  | zero => exact Fin.elim0 i
  | succ r ih =>
    refine Fin.cases ?_ (fun j => ?_) i
    · have h0 : unitCoefficient (K := K) (0 : Fin (r+1)) 0 = 1 := if_pos rfl
      have ht : (fun j : Fin r => unitCoefficient (K := K) (0 : Fin (r+1)) j.succ) = 0 := by
        funext j
        exact if_neg (Fin.succ_ne_zero j)
      funext k
      change unitCoefficient (K := K) (0 : Fin (r+1)) 0 * v 0 k +
        combine (fun j : Fin r => v j.succ)
          (fun j : Fin r => unitCoefficient (K := K) (0 : Fin (r+1)) j.succ) k = v 0 k
      rw [h0, ht, combine_zero, Pi.zero_apply, one_mul, add_zero]
    · have h0 : unitCoefficient (K := K) j.succ 0 = 0 := if_neg (Ne.symm (Fin.succ_ne_zero j))
      have ht : (fun l : Fin r => unitCoefficient (K := K) j.succ l.succ) = unitCoefficient j := by
        funext l
        simp only [unitCoefficient, Fin.succ_inj]
      funext k
      change unitCoefficient (K := K) j.succ 0 * v 0 k +
        combine (fun l : Fin r => v l.succ)
          (fun l : Fin r => unitCoefficient (K := K) j.succ l.succ) k = v j.succ k
      rw [h0, ht, ih, zero_mul, zero_add]

def generator (v : Fin r → Fin d → K) (i : Fin r) : GramSpan v :=
  classOf v (unitCoefficient i)

theorem realize_generator (v : Fin r → Fin d → K) (i : Fin r) :
    realize v (generator v i) = v i := combine_unit v i

theorem inner_generators (v : Fin r → Fin d → K) (i j : Fin r) :
    inner v (generator v i) (generator v j) = gram v i j := by
  change dot (realize v (generator v i)) (realize v (generator v j)) = _
  rw [realize_generator, realize_generator]
  rfl

theorem permute_unit (σ : Equiv.Perm (Fin r)) (i : Fin r) :
    permute σ (unitCoefficient (K := K) i) = unitCoefficient (σ i) := by
  funext j
  change (if σ.symm j = i then (1 : K) else 0) =
    (if j = σ i then 1 else 0)
  by_cases h : σ.symm j = i
  · have hj : j = σ i := by
      have hh := congrArg σ h
      rw [σ.apply_symm_apply] at hh
      exact hh
    rw [if_pos h, if_pos hj]
  · have hj : j ≠ σ i := by
      intro hj
      apply h
      rw [hj, σ.symm_apply_apply]
    rw [if_neg h, if_neg hj]

theorem inverse_gram_invariant (v : Fin r → Fin d → K)
    (σ : Equiv.Perm (Fin r))
    (h : ∀ i j, gram v (σ i) (σ j) = gram v i j) :
    ∀ i j, gram v (σ.symm i) (σ.symm j) = gram v i j := by
  intro i j
  have hh := h (σ.symm i) (σ.symm j)
  rw [σ.apply_symm_apply, σ.apply_symm_apply] at hh
  exact hh.symm

/-- Necessity needs no linearity assumption on the map. -/
theorem gram_invariant_of_generator_map (v : Fin r → Fin d → K)
    (σ : Equiv.Perm (Fin r)) (R : GramSpan v → GramSpan v)
    (hinner : ∀ x y, inner v (R x) (R y) = inner v x y)
    (hgenerator : ∀ i, R (generator v i) = generator v (σ i)) :
    ∀ i j, gram v (σ i) (σ j) = gram v i j := by
  intro i j
  have h := hinner (generator v i) (generator v j)
  rw [hgenerator, hgenerator, inner_generators, inner_generators] at h
  exact h

section Ordered
variable [LinearOrder K] [IsStrictOrderedRing K]

def permutationEquiv (v : Fin r → Fin d → K) (σ : Equiv.Perm (Fin r))
    (h : ∀ i j, gram v (σ i) (σ j) = gram v i j) : GramSpan v ≃ GramSpan v where
  toFun := descend v (permute σ) (permute_preserves_gram v σ h)
  invFun := descend v (permute σ.symm)
    (permute_preserves_gram v σ.symm (inverse_gram_invariant v σ h))
  left_inv := by
    intro q
    refine Quotient.inductionOn q ?_
    intro a
    change classOf v (permute σ.symm (permute σ a)) = classOf v a
    apply congrArg (classOf v)
    funext i
    exact congrArg a (σ.symm_apply_apply i)
  right_inv := by
    intro q
    refine Quotient.inductionOn q ?_
    intro a
    change classOf v (permute σ (permute σ.symm a)) = classOf v a
    apply congrArg (classOf v)
    funext i
    exact congrArg a (σ.apply_symm_apply i)

theorem permutationEquiv_classOf (v : Fin r → Fin d → K)
    (σ : Equiv.Perm (Fin r)) (h : ∀ i j, gram v (σ i) (σ j) = gram v i j)
    (a : Fin r → K) :
    permutationEquiv v σ h (classOf v a) = classOf v (permute σ a) := rfl

theorem permutationEquiv_preserves_inner (v : Fin r → Fin d → K)
    (σ : Equiv.Perm (Fin r)) (h : ∀ i j, gram v (σ i) (σ j) = gram v i j)
    (x y : GramSpan v) :
    inner v (permutationEquiv v σ h x) (permutationEquiv v σ h y) = inner v x y :=
  descend_preserves_inner v (permute σ) (permute_preserves_gram v σ h) x y

theorem permutationEquiv_generator (v : Fin r → Fin d → K)
    (σ : Equiv.Perm (Fin r)) (h : ∀ i j, gram v (σ i) (σ j) = gram v i j)
    (i : Fin r) :
    permutationEquiv v σ h (generator v i) = generator v (σ i) := by
  change classOf v (permute σ (unitCoefficient i)) = classOf v (unitCoefficient (σ i))
  rw [permute_unit]

/-- The prescribed finite generator permutation has exactly one
inner-product preserving map on the represented quotient. -/
theorem permutation_map_unique (v : Fin r → Fin d → K)
    (σ : Equiv.Perm (Fin r)) (h : ∀ i j, gram v (σ i) (σ j) = gram v i j)
    (R : GramSpan v → GramSpan v)
    (hinner : ∀ x y, inner v (R x) (R y) = inner v x y)
    (hgenerator : ∀ i, R (generator v i) = generator v (σ i)) :
    R = permutationEquiv v σ h := by
  funext q
  refine Quotient.inductionOn q ?_
  intro a
  apply realize_injective v
  apply finite_landmark_rigidity v (permute σ a)
  · exact (hinner (classOf v a) (classOf v a)).trans
      (permutationEquiv_preserves_inner v σ h (classOf v a) (classOf v a)).symm
  · intro i
    have hR := hinner (classOf v a) (generator v (σ.symm i))
    have hS := permutationEquiv_preserves_inner v σ h
      (classOf v a) (generator v (σ.symm i))
    rw [hgenerator, σ.apply_symm_apply] at hR
    rw [permutationEquiv_generator, σ.apply_symm_apply] at hS
    change dot (realize v (R (classOf v a))) (realize v (generator v i)) = _ at hR
    change dot (realize v (permutationEquiv v σ h (classOf v a)))
      (realize v (generator v i)) = _ at hS
    rw [realize_generator] at hR hS
    exact hR.trans hS.symm
  · rfl

/-- Entrywise Gram invariance is precisely the realizability condition. -/
theorem permutation_realizable_iff (v : Fin r → Fin d → K)
    (σ : Equiv.Perm (Fin r)) :
    (∃ R : GramSpan v ≃ GramSpan v,
      (∀ x y, inner v (R x) (R y) = inner v x y) ∧
      ∀ i, R (generator v i) = generator v (σ i)) ↔
      ∀ i j, gram v (σ i) (σ j) = gram v i j := by
  constructor
  · rintro ⟨R, hinner, hgenerator⟩
    exact gram_invariant_of_generator_map v σ R hinner hgenerator
  · intro h
    exact ⟨permutationEquiv v σ h,
      permutationEquiv_preserves_inner v σ h, permutationEquiv_generator v σ h⟩

theorem equalGramEquiv_generator {e : ℕ}
    (v : Fin r → Fin d → K) (w : Fin r → Fin e → K)
    (hvw : ∀ i j, gram v i j = gram w i j) (i : Fin r) :
    equalGramEquiv v w hvw (generator v i) = generator w i := rfl

/-- Equal Gram realizations carry the same canonical permutation action. -/
theorem equalGramEquiv_intertwines {e : ℕ}
    (v : Fin r → Fin d → K) (w : Fin r → Fin e → K)
    (hvw : ∀ i j, gram v i j = gram w i j) (σ : Equiv.Perm (Fin r))
    (hv : ∀ i j, gram v (σ i) (σ j) = gram v i j)
    (hw : ∀ i j, gram w (σ i) (σ j) = gram w i j) (q : GramSpan v) :
    equalGramEquiv v w hvw (permutationEquiv v σ hv q) =
      permutationEquiv w σ hw (equalGramEquiv v w hvw q) := by
  refine Quotient.inductionOn q ?_
  intro a
  rfl

variable {G : Type*} [Monoid G]

/-- Only the explicitly supplied finite permutation action and its entrywise
Gram invariance are input. The represented action is constructed. -/
def coefficientActionOfPermutations (v : Fin r → Fin d → K)
    (ρ : G →* Equiv.Perm (Fin r))
    (hρ : ∀ g i j, gram v (ρ g i) (ρ g j) = gram v i j) : CoefficientAction G v where
  act g := permute (ρ g)
  one_act a := congrArg (fun σ => permute σ a) ρ.map_one
  mul_act g h a := congrArg (fun σ => permute σ a) (ρ.map_mul g h)
  gram_invariant g := permute_preserves_gram v (ρ g) (hρ g)

def permutationAction (v : Fin r → Fin d → K)
    (ρ : G →* Equiv.Perm (Fin r))
    (hρ : ∀ g i j, gram v (ρ g i) (ρ g j) = gram v i j)
    (g : G) : GramSpan v → GramSpan v :=
  action (coefficientActionOfPermutations v ρ hρ) g

theorem permutationAction_one (v : Fin r → Fin d → K)
    (ρ : G →* Equiv.Perm (Fin r))
    (hρ : ∀ g i j, gram v (ρ g i) (ρ g j) = gram v i j) (q : GramSpan v) :
    permutationAction v ρ hρ 1 q = q :=
  action_one (coefficientActionOfPermutations v ρ hρ) q

theorem permutationAction_mul (v : Fin r → Fin d → K)
    (ρ : G →* Equiv.Perm (Fin r))
    (hρ : ∀ g i j, gram v (ρ g i) (ρ g j) = gram v i j)
    (g h : G) (q : GramSpan v) :
    permutationAction v ρ hρ (g*h) q =
      permutationAction v ρ hρ g (permutationAction v ρ hρ h q) :=
  action_mul (coefficientActionOfPermutations v ρ hρ) g h q

theorem permutationAction_preserves_inner (v : Fin r → Fin d → K)
    (ρ : G →* Equiv.Perm (Fin r))
    (hρ : ∀ g i j, gram v (ρ g i) (ρ g j) = gram v i j)
    (g : G) (x y : GramSpan v) :
    inner v (permutationAction v ρ hρ g x) (permutationAction v ρ hρ g y) = inner v x y :=
  action_preserves_inner (coefficientActionOfPermutations v ρ hρ) g x y

theorem permutationAction_generator (v : Fin r → Fin d → K)
    (ρ : G →* Equiv.Perm (Fin r))
    (hρ : ∀ g i j, gram v (ρ g i) (ρ g j) = gram v i j)
    (g : G) (i : Fin r) :
    permutationAction v ρ hρ g (generator v i) = generator v (ρ g i) := by
  change classOf v (permute (ρ g) (unitCoefficient i)) = classOf v (unitCoefficient (ρ g i))
  rw [permute_unit]

/-- If the generators are distinct, the represented action has precisely the
same identifications as the supplied index-permutation action. -/
theorem permutationAction_eq_iff (v : Fin r → Fin d → K) (hv : Function.Injective v)
    (ρ : G →* Equiv.Perm (Fin r))
    (hρ : ∀ g i j, gram v (ρ g i) (ρ g j) = gram v i j) (g h : G) :
    permutationAction v ρ hρ g = permutationAction v ρ hρ h ↔ ρ g = ρ h := by
  constructor
  · intro heq
    apply Equiv.ext
    intro i
    apply hv
    have hh := congrArg (realize v) (congrFun heq (generator v i))
    rw [permutationAction_generator, permutationAction_generator,
      realize_generator, realize_generator] at hh
    exact hh
  · intro heq
    funext q
    refine Quotient.inductionOn q ?_
    intro a
    change classOf v (permute (ρ g) a) = classOf v (permute (ρ h) a)
    rw [heq]

theorem permutationAction_injective_iff (v : Fin r → Fin d → K) (hv : Function.Injective v)
    (ρ : G →* Equiv.Perm (Fin r))
    (hρ : ∀ g i j, gram v (ρ g i) (ρ g j) = gram v i j) :
    Function.Injective (permutationAction v ρ hρ) ↔ Function.Injective ρ := by
  constructor
  · intro hact g h heq
    exact hact ((permutationAction_eq_iff v hv ρ hρ g h).mpr heq)
  · intro hperm g h heq
    exact hperm ((permutationAction_eq_iff v hv ρ hρ g h).mp heq)

end Ordered
end PHI1Equivariance.PermutationRepresentation
