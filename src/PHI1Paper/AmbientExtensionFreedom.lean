module

public import PHI1Paper.ProjectiveAmbientClassification

@[expose] public section

/-! # The unused-target freedom of an ambient extension

An arbitrary orthogonal extension of a ray permutation differs uniquely
from the canonical extension by an orthogonal map fixing the occupied
span pointwise. Such a map preserves its orthogonal complement and
commutes with every canonical ray extension. These are statements about
actual ambient linear equivalences, not only quotient maps.
-/

namespace PHI1Paper.AmbientExtensionFreedom

open PhiMeans.ChoiceFree PHI1ACFree
open PHI1Choice.FiniteGram
open FiniteOrthogonalCongruence CanonicalAmbientAction ProjectiveAmbientClassification

theorem preservesPairing_symm {q : ℕ}
    (T : Coordinates q ≃ₗ[CutReal] Coordinates q) (hT : PreservesPairing T) :
    PreservesPairing T.symm := by
  intro x y
  have h := hT (T.symm x) (T.symm y)
  rw [T.apply_symm_apply,T.apply_symm_apply] at h
  exact h.symm

def FixesOccupiedSpan {r q : ℕ} (v : Fin r → Coordinates q)
    (R : Coordinates q ≃ₗ[CutReal] Coordinates q) : Prop :=
  PreservesPairing R ∧ ∀ i, R (v i)=v i

theorem fixes_finiteSpan {r q : ℕ} (v : Fin r → Coordinates q)
    (R : Coordinates q ≃ₗ[CutReal] Coordinates q) (hR : FixesOccupiedSpan v R)
    (x : Coordinates q) (hx : x∈finiteSpan v) : R x=x := by
  obtain ⟨a,ha⟩ := hx
  rw [← ha,linearEquiv_combine,funext hR.2]

theorem preserves_orthogonal_complement {r q : ℕ} (v : Fin r → Coordinates q)
    (R : Coordinates q ≃ₗ[CutReal] Coordinates q) (hR : FixesOccupiedSpan v R)
    (x : Coordinates q) (hx : ∀ i, dot (v i) x=0) : ∀ i, dot (v i) (R x)=0 := by
  intro i
  rw [← hR.2 i,hR.1,hx i]

theorem displacement_orthogonal {r q : ℕ} (v : Fin r → Coordinates q)
    (R : Coordinates q ≃ₗ[CutReal] Coordinates q) (hR : FixesOccupiedSpan v R)
    (x : Coordinates q) : ∀ i, dot (v i) (R x-x)=0 := by
  intro i
  have h := hR.1 (v i) x
  rw [hR.2 i] at h
  rw [dot_sub_right_pi,h,sub_self]

theorem canonical_extension_commutes_with_freedom
    (em : ∀ P : Prop, P ∨ ¬P) {r q : ℕ} (v : Fin r → Coordinates q)
    (σ : Equiv.Perm (Fin r)) (hσ : PSDPermutations.Invariant (gram v) σ)
    (R : Coordinates q ≃ₗ[CutReal] Coordinates q) (hR : FixesOccupiedSpan v R) :
    R.trans (ambientAction em v σ hσ)=(ambientAction em v σ hσ).trans R := by
  let S := ambientAction em v σ hσ
  have hS : ExtendsPermutation v σ S := ambientAction_spec em v σ hσ
  apply LinearEquiv.ext
  intro x
  have hFixS : S (R x-x)=R x-x :=
    ambientAction_fixes_orthogonal_complement em v σ hσ _ (displacement_orthogonal v R hR x)
  have hFixR : R (S x-x)=S x-x := fixes_finiteSpan v R hR _ (hS.2.2 x)
  have hs : S (R x)-S x=R x-x := by
    have hmap : S (R x-x)=S (R x)-S x := linearEquiv_subtract_native S _ _
    rwa [hmap] at hFixS
  have hr : R (S x)-R x=S x-x := by
    have hmap : R (S x-x)=R (S x)-R x := linearEquiv_subtract_native R _ _
    rwa [hmap] at hFixR
  change S (R x)=R (S x)
  funext j
  have hsj := congrFun hs j
  have hrj := congrFun hr j
  change S (R x) j-S x j=R x j-x j at hsj
  change R (S x) j-R x j=S x j-x j at hrj
  calc
    S (R x) j=(R x j-x j)+S x j := (sub_eq_iff_eq_add).mp hsj
    _ = (S x j-x j)+R x j := by ring
    _ = R (S x) j := ((sub_eq_iff_eq_add).mp hrj).symm

/-- Exact freedom in an arbitrary ambient extension. The factor R fixes
the occupied span; the canonical factor fixes the orthogonal complement. -/
theorem extension_iff_unique_complement_factor
    (em : ∀ P : Prop, P ∨ ¬P) {r q : ℕ} (v : Fin r → Coordinates q)
    (σ : Equiv.Perm (Fin r)) (hσ : PSDPermutations.Invariant (gram v) σ)
    (T : Coordinates q ≃ₗ[CutReal] Coordinates q) :
    (PreservesPairing T ∧ ∀ i, T (v i)=v (σ i)) ↔
    ∃! R : Coordinates q ≃ₗ[CutReal] Coordinates q,
      FixesOccupiedSpan v R ∧ R.trans (ambientAction em v σ hσ)=T := by
  let S := ambientAction em v σ hσ
  have hS : ExtendsPermutation v σ S := ambientAction_spec em v σ hσ
  constructor
  · rintro ⟨hT,hTv⟩
    let R := T.trans S.symm
    have hR : FixesOccupiedSpan v R := by
      refine ⟨fun x y => ((preservesPairing_symm S hS.1) (T x) (T y)).trans (hT x y),?_⟩
      intro i
      change S.symm (T (v i))=v i
      rw [hTv,← hS.2.1,S.symm_apply_apply]
    have hRT : R.trans S=T := by
      apply LinearEquiv.ext
      intro x
      exact S.apply_symm_apply (T x)
    refine ⟨R,⟨hR,hRT⟩,?_⟩
    rintro U ⟨_,hUT⟩
    apply LinearEquiv.ext
    intro x
    apply S.injective
    have h := congrArg (fun E : Coordinates q ≃ₗ[CutReal] Coordinates q => E x) hUT
    change S (U x)=T x at h
    change S (U x)=S (S.symm (T x))
    rw [S.apply_symm_apply]
    exact h
  · rintro ⟨R,⟨hR,hRT⟩,_⟩
    rw [← hRT]
    refine ⟨fun x y => (hS.1 (R x) (R y)).trans (hR.1 x y),?_⟩
    intro i
    change S (R (v i))=v (σ i)
    rw [hR.2,hS.2.1]

end PHI1Paper.AmbientExtensionFreedom
