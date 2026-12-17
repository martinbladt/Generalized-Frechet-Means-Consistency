module

public import PHI1Paper.CutUniqueValue
public import PHI1Paper.ProperTreeSymmetry

@[expose] public section

/-! # A canonical coherent action on the whole coordinate target

A Gram-preserving permutation of a finite family has a unique orthogonal
extension whose displacement lies in that family's span. The extension
fixes its orthogonal complement. Unique native-real values define all
these extensions simultaneously, and uniqueness proves the action laws.
-/

namespace PHI1Paper.CanonicalAmbientAction

open PhiMeans.ChoiceFree PHI1ACFree
open PHI1Choice.FiniteGram PSDGram
open PHI1Equivariance.PermutationRepresentation
open FiniteOrthogonalCongruence

theorem combine_add_coefficients {r q : ℕ} (v : Fin r → Coordinates q)
    (a b : Fin r → CutReal) : combine v (a+b)=combine v a+combine v b := by
  funext j
  rw [combine_apply,Pi.add_apply,combine_apply,combine_apply,dot_add_left]

theorem combine_smul_coefficients {r q : ℕ} (v : Fin r → Coordinates q)
    (c : CutReal) (a : Fin r → CutReal) : combine v (c • a)=c • combine v a := by
  funext j
  rw [combine_apply,Pi.smul_apply,smul_eq_mul,combine_apply]
  exact dot_smul_left c a _

def finiteSpan {r q : ℕ} (v : Fin r → Coordinates q) : Submodule CutReal (Coordinates q) where
  carrier x := ∃ a : Fin r → CutReal, combine v a=x
  zero_mem' := ⟨0,combine_zero v⟩
  add_mem' := by
    rintro x y ⟨a,rfl⟩ ⟨b,rfl⟩
    exact ⟨a+b,combine_add_coefficients v a b⟩
  smul_mem' := by
    rintro c x ⟨a,rfl⟩
    exact ⟨c • a,combine_smul_coefficients v c a⟩

theorem family_mem_finiteSpan {r q : ℕ} (v : Fin r → Coordinates q) (i : Fin r) :
    v i∈finiteSpan v := ⟨unitCoefficient i,combine_unit v i⟩

theorem dot_span_eq_zero {r q : ℕ} (v : Fin r → Coordinates q)
    (x y : Coordinates q) (hy : y∈finiteSpan v) (hx : ∀ i, dot (v i) x=0) : dot y x=0 := by
  obtain ⟨a,ha⟩ := hy
  rw [← ha,dot_combine_left]
  have hzero : (fun i => dot (v i) x)=(0 : Fin r → CutReal) := funext hx
  rw [hzero,dot_comm,dot_zero_left]

theorem span_orthogonal_zero {r q : ℕ} (v : Fin r → Coordinates q)
    (x : Coordinates q) (hx : x∈finiteSpan v) (horth : ∀ i, dot (v i) x=0) : x=0 :=
  (CutEuclideanGram.dot_self_zero_iff x).mp (dot_span_eq_zero v x x hx horth)

def ExtendsPermutation {r q : ℕ} (v : Fin r → Coordinates q)
    (σ : Equiv.Perm (Fin r)) (T : Coordinates q ≃ₗ[CutReal] Coordinates q) : Prop :=
  PreservesPairing T ∧ (∀ i, T (v i)=v (σ i)) ∧ ∀ x, T x-x∈finiteSpan v

theorem extension_unique {r q : ℕ} (v : Fin r → Coordinates q)
    (σ : Equiv.Perm (Fin r)) (S T : Coordinates q ≃ₗ[CutReal] Coordinates q)
    (hS : ExtendsPermutation v σ S) (hT : ExtendsPermutation v σ T) : S=T := by
  apply LinearEquiv.ext
  intro x
  have hmem : S x-T x∈finiteSpan v := by
    have h := (finiteSpan v).sub_mem (hS.2.2 x) (hT.2.2 x)
    simpa only [sub_sub_sub_cancel_right] using h
  apply sub_eq_zero.mp
  apply span_orthogonal_zero v _ hmem
  intro i
  have hs := hS.1 (v (σ.symm i)) x
  have ht := hT.1 (v (σ.symm i)) x
  rw [hS.2.1,σ.apply_symm_apply] at hs
  rw [hT.2.1,σ.apply_symm_apply] at ht
  rw [dot_sub_right_pi,hs,ht,sub_self]

theorem exists_unique_extension
    (em : ∀ P : Prop, P ∨ ¬P) {r q : ℕ} (v : Fin r → Coordinates q)
    (σ : Equiv.Perm (Fin r)) (hσ : PSDPermutations.Invariant (gram v) σ) :
    ∃! T : Coordinates q ≃ₗ[CutReal] Coordinates q, ExtendsPermutation v σ T := by
  obtain ⟨T,hT,hTv,hTrange⟩ := exists_orthogonal_congruence em v (fun i => v (σ i))
    (fun i j => (hσ i j).symm)
  have hgood : ExtendsPermutation v σ T :=
    ⟨hT,hTv,hTrange (finiteSpan v) (family_mem_finiteSpan v)
      (fun i => family_mem_finiteSpan v (σ i))⟩
  exact ⟨T,hgood,fun S hS => extension_unique v σ S T hS hgood⟩

def ambientAction (em : ∀ P : Prop, P ∨ ¬P) {r q : ℕ} (v : Fin r → Coordinates q)
    (σ : Equiv.Perm (Fin r)) (hσ : PSDPermutations.Invariant (gram v) σ) :
    Coordinates q ≃ₗ[CutReal] Coordinates q :=
  CutUniqueValue.linearEquivOfUnique (ExtendsPermutation v σ) (exists_unique_extension em v σ hσ)

theorem ambientAction_spec (em : ∀ P : Prop, P ∨ ¬P) {r q : ℕ} (v : Fin r → Coordinates q)
    (σ : Equiv.Perm (Fin r)) (hσ : PSDPermutations.Invariant (gram v) σ) :
    ExtendsPermutation v σ (ambientAction em v σ hσ) :=
  CutUniqueValue.linearEquivOfUnique_spec _ _

theorem ambientAction_identity (em : ∀ P : Prop, P ∨ ¬P) {r q : ℕ}
    (v : Fin r → Coordinates q) :
    ambientAction em v (Equiv.refl _) (fun _ _ => rfl)=
      LinearEquiv.refl CutReal (Coordinates q) := by
  apply extension_unique v (Equiv.refl _) _ _ (ambientAction_spec em v _ _)
  refine ⟨fun _ _ => rfl,fun _ => rfl,?_⟩
  intro x
  change x-x∈finiteSpan v
  rw [sub_self]
  exact (finiteSpan v).zero_mem

theorem invariant_composition {r q : ℕ} (v : Fin r → Coordinates q)
    (σ τ : Equiv.Perm (Fin r)) (hσ : PSDPermutations.Invariant (gram v) σ)
    (hτ : PSDPermutations.Invariant (gram v) τ) :
    PSDPermutations.Invariant (gram v) (τ.trans σ) :=
  fun i j => (hσ (τ i) (τ j)).trans (hτ i j)

theorem ambientAction_composition (em : ∀ P : Prop, P ∨ ¬P) {r q : ℕ}
    (v : Fin r → Coordinates q) (σ τ : Equiv.Perm (Fin r))
    (hσ : PSDPermutations.Invariant (gram v) σ) (hτ : PSDPermutations.Invariant (gram v) τ) :
    ambientAction em v (τ.trans σ) (invariant_composition v σ τ hσ hτ)=
      (ambientAction em v τ hτ).trans (ambientAction em v σ hσ) := by
  let S := ambientAction em v σ hσ
  let T := ambientAction em v τ hτ
  have hS : ExtendsPermutation v σ S := ambientAction_spec em v σ hσ
  have hT : ExtendsPermutation v τ T := ambientAction_spec em v τ hτ
  apply extension_unique v (τ.trans σ) _ _ (ambientAction_spec em v _ _)
  refine ⟨fun x y => (hS.1 (T x) (T y)).trans (hT.1 x y),?_,?_⟩
  · intro i
    change S (T (v i))=v (σ (τ i))
    rw [hT.2.1,hS.2.1]
  · intro x
    have h := (finiteSpan v).add_mem (hS.2.2 (T x)) (hT.2.2 x)
    change S (T x)-x∈finiteSpan v
    have he : (S (T x)-T x)+(T x-x)=S (T x)-x := by
      funext j
      simp only [Pi.sub_apply,Pi.add_apply]
      ring
    rwa [he] at h

theorem ambientAction_fixes_orthogonal_complement
    (em : ∀ P : Prop, P ∨ ¬P) {r q : ℕ} (v : Fin r → Coordinates q)
    (σ : Equiv.Perm (Fin r)) (hσ : PSDPermutations.Invariant (gram v) σ)
    (x : Coordinates q) (hx : ∀ i, dot (v i) x=0) : ambientAction em v σ hσ x=x := by
  let T := ambientAction em v σ hσ
  have hT : ExtendsPermutation v σ T := ambientAction_spec em v σ hσ
  have hcross := dot_span_eq_zero v x (T x-x) (hT.2.2 x) hx
  rw [dot_sub_left_pi] at hcross
  have hcross' : dot (T x) x=dot x x := sub_eq_zero.mp hcross
  apply sub_eq_zero.mp
  apply (CutEuclideanGram.dot_self_zero_iff _).mp
  rw [dot_sub_self,hT.1 x x,dot_comm x (T x),hcross']
  ring

end PHI1Paper.CanonicalAmbientAction
