module

public import PHI1ACFree.CutQuotientMetric
public import PHI1Paper.FiniteOrthogonalCongruence

@[expose] public section

/-! # Actual linear factor maps and linear symmetries of the native Gram quotient

The quotient module operations are defined by descent. The constructions below
bundle their linearity without choosing a representative, a factor, or a basis.
Distance preservation refers to the canonical square-root quotient metric.
-/

namespace PHI1Paper.NativeGramLinearAction

open PhiMeans.ChoiceFree
open PHI1Choice.FiniteGram
open PHI1ACFree.PSDGram PHI1ACFree.PSDQuotient PHI1ACFree.PSDModule
open PHI1ACFree.PSDPermutations PHI1ACFree.CutQuotientMetric
open PHI1Equivariance.PermutationRepresentation

variable {r d : ℕ}

def canonicalLinearEquiv (M : Fin r → Fin r → CutReal)
    (σ : Equiv.Perm (Fin r)) (hσ : Invariant M σ) :
    Space M ≃ₗ[CutReal] Space M where
  toEquiv := permutationEquiv M σ hσ
  map_add' x y := by
    refine Quotient.inductionOn₂ x y ?_
    intro a b
    rfl
  map_smul' t x := by
    refine Quotient.inductionOn x ?_
    intro a
    rfl

theorem canonicalLinearEquiv_pairing (M : Fin r → Fin r → CutReal)
    (hM : Symmetric M) (σ : Equiv.Perm (Fin r)) (hσ : Invariant M σ)
    (x y : Space M) :
    pairing M hM (canonicalLinearEquiv M σ hσ x)
      (canonicalLinearEquiv M σ hσ y)=pairing M hM x y :=
  action_pairing M hM σ hσ x y

theorem canonicalLinearEquiv_distance (M : Fin r → Fin r → CutReal)
    (hM : PositiveSemidefinite M) (σ : Equiv.Perm (Fin r))
    (hσ : Invariant M σ) (x y : Space M) :
    distance M hM (canonicalLinearEquiv M σ hσ x)
      (canonicalLinearEquiv M σ hσ y)=distance M hM x y :=
  canonical_action_preserves_distance M hM σ hσ x y

theorem canonicalLinearEquiv_basis (M : Fin r → Fin r → CutReal)
    (σ : Equiv.Perm (Fin r)) (hσ : Invariant M σ) (i : Fin r) :
    canonicalLinearEquiv M σ hσ (basisPoint M i)=basisPoint M (σ i) :=
  action_basisPoint M σ hσ i

theorem canonicalLinearEquiv_identity (M : Fin r → Fin r → CutReal)
    (x : Space M) : canonicalLinearEquiv M (Equiv.refl _) (fun _ _ => rfl) x=x :=
  action_identity M x

theorem canonicalLinearEquiv_composition (M : Fin r → Fin r → CutReal)
    (σ τ : Equiv.Perm (Fin r)) (hσ : Invariant M σ) (hτ : Invariant M τ)
    (x : Space M) :
    canonicalLinearEquiv M (τ.trans σ) (fun i j => (hσ (τ i) (τ j)).trans (hτ i j)) x=
      canonicalLinearEquiv M σ hσ (canonicalLinearEquiv M τ hτ x) :=
  action_composition M σ τ hσ hτ x

def factorLinearMap (M : Fin r → Fin r → CutReal)
    (v : Fin r → Fin d → CutReal) (hv : ∀ i j, gram v i j=M i j) :
    Space M →ₗ[CutReal] (Fin d → CutReal) where
  toFun := factorMap M v hv
  map_add' x y := by
    refine Quotient.inductionOn₂ x y ?_
    intro a b
    change combine v (a+b)=combine v a+combine v b
    funext j
    rw [combine_apply,Pi.add_apply,combine_apply,combine_apply,dot_add_left]
  map_smul' t x := by
    refine Quotient.inductionOn x ?_
    intro a
    change combine v (fun i => t*a i)=(fun j => t*combine v a j)
    funext j
    rw [combine_apply,dot_scale_left,combine_apply]

theorem factorLinearMap_injective (M : Fin r → Fin r → CutReal)
    (v : Fin r → Fin d → CutReal) (hv : ∀ i j, gram v i j=M i j) :
    Function.Injective (factorLinearMap M v hv) := factorMap_injective M v hv

theorem factorLinearMap_isometry (M : Fin r → Fin r → CutReal)
    (hM : PositiveSemidefinite M) (v : Fin r → Fin d → CutReal)
    (hv : ∀ i j, gram v i j=M i j) (x y : Space M) :
    distance M hM x y=CutEuclidean.distanceData.dist
      (factorLinearMap M v hv x) (factorLinearMap M v hv y) :=
  distance_eq_coordinate_distance M hM v hv x y

theorem exists_linear_isometric_realization (em : ∀ P : Prop, P ∨ ¬P)
    (M : Fin r → Fin r → CutReal) (hM : PositiveSemidefinite M) :
    ∃ T : Space M →ₗ[CutReal] (Fin r → CutReal),
      Function.Injective T ∧
      ∀ x y, distance M hM x y=CutEuclidean.distanceData.dist (T x) (T y) := by
  obtain ⟨v,hv⟩ := PHI1ACFree.CutCoordinates.exists_gram_factor em M hM
  exact ⟨factorLinearMap M v hv,factorLinearMap_injective M v hv,
    factorLinearMap_isometry M hM v hv⟩

theorem linear_generator_symmetry_iff (M : Fin r → Fin r → CutReal)
    (hM : Symmetric M) (σ : Equiv.Perm (Fin r)) :
    (∃ T : Space M ≃ₗ[CutReal] Space M,
      (∀ x y, pairing M hM (T x) (T y)=pairing M hM x y) ∧
      ∀ i, T (basisPoint M i)=basisPoint M (σ i)) ↔ Invariant M σ := by
  constructor
  · rintro ⟨T,hpair,hgen⟩
    exact invariant_of_generator_map M hM σ T hpair hgen
  · intro hσ
    exact ⟨canonicalLinearEquiv M σ hσ,canonicalLinearEquiv_pairing M hM σ hσ,
      canonicalLinearEquiv_basis M σ hσ⟩

theorem linear_generator_symmetry_unique (M : Fin r → Fin r → CutReal)
    (hM : Symmetric M) (σ : Equiv.Perm (Fin r)) (hσ : Invariant M σ)
    (T : Space M ≃ₗ[CutReal] Space M)
    (hpair : ∀ x y, pairing M hM (T x) (T y)=pairing M hM x y)
    (hgen : ∀ i, T (basisPoint M i)=basisPoint M (σ i)) :
    T=canonicalLinearEquiv M σ hσ := by
  apply LinearEquiv.ext
  intro x
  exact congrFun (action_unique M hM σ hσ T hpair hgen) x

end PHI1Paper.NativeGramLinearAction
