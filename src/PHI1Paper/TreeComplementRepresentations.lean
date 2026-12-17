module

public import PHI1Paper.TreeEquivariantExistence
public import PHI1Paper.AmbientExtensionFreedom

@[expose] public section

/-! # Coherent arbitrary actions on the unused orthogonal complement

A supplied orthogonal representation fixing the occupied finite span
commutes with every canonical extension. Their pointwise product is an
actual group representation with exactly the same tree equivariance.
-/
namespace PHI1Paper.TreeComplementRepresentations

open PhiMeans.ChoiceFree PHI1ACFree PHI1Choice.FiniteGram
open SourceCentering SourceConeMetric
open ProperTreeCoordinates GeneralTreeGram TreeRayPoints ProjectiveGramClassification
open GeneralConeGram ConeAxis ConeGramClassification
open ProperTreeSymmetry FiniteOrthogonalCongruence CanonicalAmbientAction
open ProjectiveAmbientClassification ConeAmbientClassification AmbientExtensionFreedom
open TreeEquivariantExistence

local instance (priority := 3000) leafGroup (n : ℕ) : Group (Equiv.Perm (Fin n)) :=
  leafPermutationGroup n

/-- The actual product homomorphism of two commuting ambient representations. -/
def productRepresentation {G : Type*} [Monoid G] {q : ℕ}
    (A R : G →* (Coordinates q ≃ₗ[CutReal] Coordinates q))
    (hcomm : ∀ g h, R g*A h=A h*R g) :
    G →* (Coordinates q ≃ₗ[CutReal] Coordinates q) where
  toFun g := A g*R g
  map_one' := by rw [A.map_one,R.map_one,one_mul]
  map_mul' g h := by
    change A (g*h)*R (g*h)=(A g*R g)*(A h*R h)
    rw [A.map_mul,R.map_mul]
    calc
      (A g*A h)*(R g*R h)=A g*((A h*R g)*R h) := by simp only [mul_assoc]
      _ = A g*((R g*A h)*R h) := by rw [hcomm g h]
      _ = (A g*R g)*(A h*R h) := by simp only [mul_assoc]

theorem productRepresentation_pairing {G : Type*} [Monoid G] {q : ℕ}
    (A R : G →* (Coordinates q ≃ₗ[CutReal] Coordinates q))
    (hcomm : ∀ g h, R g*A h=A h*R g)
    (hA : ∀ g, PreservesPairing (A g)) (hR : ∀ g, PreservesPairing (R g)) (g : G) :
    PreservesPairing (productRepresentation A R hcomm g) :=
  fun x y => (hA g (R g x) (R g y)).trans (hR g x y)

def projectiveComplementRepresentation
    (em : ∀ P : Prop, P ∨ ¬P) {n q : ℕ} (hn : 2≤n)
    (f : ProjectiveTree n → Coordinates q) (Γ : Subgroup (Equiv.Perm (Fin n)))
    (hΓ : ∀ σ : Γ, PSDPermutations.Invariant (gram (rayImages em hn f)) (indexPermutation σ.val))
    (R : Γ →* (Coordinates q ≃ₗ[CutReal] Coordinates q))
    (hR : ∀ σ, FixesOccupiedSpan (rayImages em hn f) (R σ)) :
    Γ →* (Coordinates q ≃ₗ[CutReal] Coordinates q) :=
  productRepresentation (projectiveRepresentation em hn f Γ hΓ) R (fun σ τ =>
    (canonical_extension_commutes_with_freedom em (rayImages em hn f)
      (indexPermutation τ.val) (hΓ τ) (R σ) (hR σ)).symm)

theorem projectiveComplementRepresentation_pairing
    (em : ∀ P : Prop, P ∨ ¬P) {n q : ℕ} (hn : 2≤n)
    (f : ProjectiveTree n → Coordinates q) (Γ : Subgroup (Equiv.Perm (Fin n)))
    (hΓ : ∀ σ : Γ, PSDPermutations.Invariant (gram (rayImages em hn f)) (indexPermutation σ.val))
    (R : Γ →* (Coordinates q ≃ₗ[CutReal] Coordinates q))
    (hR : ∀ σ, FixesOccupiedSpan (rayImages em hn f) (R σ)) (σ : Γ) :
    PreservesPairing (projectiveComplementRepresentation em hn f Γ hΓ R hR σ) :=
  productRepresentation_pairing _ _ _
    (projectiveRepresentation_pairing em hn f Γ hΓ) (fun τ => (hR τ).1) σ

theorem projectiveComplementRepresentation_equivariant
    (em : ∀ P : Prop, P ∨ ¬P) {n q : ℕ} (hn : 2≤n)
    (f : ProjectiveTree n → Coordinates q) (hf : PreservesFullCells f)
    (hs : f (star em hn)=0) (Γ : Subgroup (Equiv.Perm (Fin n)))
    (hΓ : ∀ σ : Γ, PSDPermutations.Invariant (gram (rayImages em hn f)) (indexPermutation σ.val))
    (R : Γ →* (Coordinates q ≃ₗ[CutReal] Coordinates q))
    (hR : ∀ σ, FixesOccupiedSpan (rayImages em hn f) (R σ)) (σ : Γ) (x : ProjectiveTree n) :
    projectiveComplementRepresentation em hn f Γ hΓ R hR σ (f x)=
      f (NormalizedTreeSymmetry.projectiveRelabel σ.val x) := by
  have hx : f x∈finiteSpan (rayImages em hn f) := by
    refine ⟨coordinates x.val,?_⟩
    exact (congrFun (full_cell_map_reconstruction em hn f hf hs) x).symm
  change projectiveRepresentation em hn f Γ hΓ σ (R σ (f x))=_
  rw [fixes_finiteSpan _ _ (hR σ) _ hx]
  exact projectiveRepresentation_equivariant em hn f hf hs Γ hΓ σ x

def coneComplementRepresentation
    (em : ∀ P : Prop, P ∨ ¬P) {n q : ℕ} (hn : 2≤n)
    (J : ConeTree n → Coordinates q) (hJ : PreservesFullConeCells J) (hJ0 : J (origin n)=0)
    (Γ : Subgroup (Equiv.Perm (Fin n)))
    (hΓ : ∀ σ : Γ, PSDPermutations.Invariant (gram (coneRayImages em hn J)) (indexPermutation σ.val))
    (R : Γ →* (Coordinates q ≃ₗ[CutReal] Coordinates q))
    (hR : ∀ σ, FixesOccupiedSpan (axisFamily em hn J) (R σ)) :
    Γ →* (Coordinates q ≃ₗ[CutReal] Coordinates q) :=
  productRepresentation (coneRepresentation em hn J hJ hJ0 Γ hΓ) R (fun σ τ =>
    (canonical_extension_commutes_with_freedom em (axisFamily em hn J)
      (adjoinPermutation (indexPermutation τ.val))
      (axisFamily_invariant em hn J hJ hJ0 τ.val (hΓ τ)) (R σ) (hR σ)).symm)

theorem coneComplementRepresentation_pairing
    (em : ∀ P : Prop, P ∨ ¬P) {n q : ℕ} (hn : 2≤n)
    (J : ConeTree n → Coordinates q) (hJ : PreservesFullConeCells J) (hJ0 : J (origin n)=0)
    (Γ : Subgroup (Equiv.Perm (Fin n)))
    (hΓ : ∀ σ : Γ, PSDPermutations.Invariant (gram (coneRayImages em hn J)) (indexPermutation σ.val))
    (R : Γ →* (Coordinates q ≃ₗ[CutReal] Coordinates q))
    (hR : ∀ σ, FixesOccupiedSpan (axisFamily em hn J) (R σ)) (σ : Γ) :
    PreservesPairing (coneComplementRepresentation em hn J hJ hJ0 Γ hΓ R hR σ) :=
  productRepresentation_pairing _ _ _
    (coneRepresentation_pairing em hn J hJ hJ0 Γ hΓ) (fun τ => (hR τ).1) σ

theorem coneComplementRepresentation_equivariant
    (em : ∀ P : Prop, P ∨ ¬P) {n q : ℕ} (hn : 2≤n)
    (J : ConeTree n → Coordinates q) (hJ : PreservesFullConeCells J) (hJ0 : J (origin n)=0)
    (Γ : Subgroup (Equiv.Perm (Fin n)))
    (hΓ : ∀ σ : Γ, PSDPermutations.Invariant (gram (coneRayImages em hn J)) (indexPermutation σ.val))
    (R : Γ →* (Coordinates q ≃ₗ[CutReal] Coordinates q))
    (hR : ∀ σ, FixesOccupiedSpan (axisFamily em hn J) (R σ)) (σ : Γ) (x : ConeTree n) :
    coneComplementRepresentation em hn J hJ hJ0 Γ hΓ R hR σ (J x)=J (coneRelabel σ.val x) := by
  have hx : J x∈finiteSpan (axisFamily em hn J) := by
    refine ⟨Fin.cases (mass x.val) (coordinates x.val),?_⟩
    exact (congrFun (full_cone_map_reconstruction em hn J hJ hJ0) x).symm
  change coneRepresentation em hn J hJ hJ0 Γ hΓ σ (R σ (J x))=_
  rw [fixes_finiteSpan _ _ (hR σ) _ hx]
  exact coneRepresentation_equivariant em hn J hJ hJ0 Γ hΓ σ x

end PHI1Paper.TreeComplementRepresentations
