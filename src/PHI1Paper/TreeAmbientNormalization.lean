module

public import PHI1Paper.ConeAmbientClassification

@[expose] public section

/-! # Removing the normalization by explicit translation

The centered classification covers every actual full-cell map. Translating
the star image, or the cone apex image, to zero preserves both the metric
condition and injectivity. The ambient congruence and leaf actions therefore
give literal affine formulas for maps with arbitrary basepoint images.
-/

namespace PHI1Paper.TreeAmbientNormalization

open PhiMeans.ChoiceFree PHI1ACFree
open PHI1Choice.FiniteGram
open SourceCentering SourceConeMetric
open GeneralTreeGram TreeRayPoints ProjectiveGramClassification
open GeneralConeGram ConeAxis ConeGramClassification
open ProperTreeSymmetry FiniteOrthogonalCongruence
open ProjectiveAmbientClassification ConeAmbientClassification

def projectiveCentered (em : ∀ P : Prop, P ∨ ¬P) {n q : ℕ} (hn : 2 ≤ n)
    (f : ProjectiveTree n → Coordinates q) (x : ProjectiveTree n) : Coordinates q :=
  f x-f (star em hn)

theorem projectiveCentered_star (em : ∀ P : Prop, P ∨ ¬P) {n q : ℕ} (hn : 2 ≤ n)
    (f : ProjectiveTree n → Coordinates q) : projectiveCentered em hn f (star em hn)=0 := sub_self _

theorem projectiveCentered_full_cells (em : ∀ P : Prop, P ∨ ¬P) {n q : ℕ} (hn : 2 ≤ n)
    (f : ProjectiveTree n → Coordinates q) (hf : PreservesFullCells f) :
    PreservesFullCells (projectiveCentered em hn f) := by
  intro k F hF x y hx hy
  change CutEuclidean.distanceData.dist (f x-f (star em hn)) (f y-f (star em hn))=_
  rw [distance_sub_same]
  exact hf F hF x y hx hy

theorem projectiveCentered_injective_iff (em : ∀ P : Prop, P ∨ ¬P) {n q : ℕ} (hn : 2 ≤ n)
    (f : ProjectiveTree n → Coordinates q) :
    Function.Injective (projectiveCentered em hn f) ↔ Function.Injective f := by
  constructor
  · intro h x y he
    apply h
    exact congrArg (fun z => z-f (star em hn)) he
  · intro h x y he
    apply h
    have hh := congrArg (fun z => z+f (star em hn)) he
    change (f x-f (star em hn))+f (star em hn)=(f y-f (star em hn))+f (star em hn) at hh
    simpa only [sub_add_cancel] using hh

def coneCentered {n q : ℕ} (J : ConeTree n → Coordinates q) (x : ConeTree n) : Coordinates q :=
  J x-J (origin n)

theorem coneCentered_origin {n q : ℕ} (J : ConeTree n → Coordinates q) :
    coneCentered J (origin n)=0 := sub_self _

theorem coneCentered_full_cells {n q : ℕ} (J : ConeTree n → Coordinates q)
    (hJ : PreservesFullConeCells J) : PreservesFullConeCells (coneCentered J) := by
  intro k F hF x y hx hy
  change CutEuclidean.distanceData.dist (J x-J (origin n)) (J y-J (origin n))=_
  rw [distance_sub_same]
  exact hJ F hF x y hx hy

theorem coneCentered_injective_iff {n q : ℕ} (J : ConeTree n → Coordinates q) :
    Function.Injective (coneCentered J) ↔ Function.Injective J := by
  constructor
  · intro h x y he
    apply h
    exact congrArg (fun z => z-J (origin n)) he
  · intro h x y he
    apply h
    have hh := congrArg (fun z => z+J (origin n)) he
    change (J x-J (origin n))+J (origin n)=(J y-J (origin n))+J (origin n) at hh
    simpa only [sub_add_cancel] using hh

theorem coneRayImages_centered (em : ∀ P : Prop, P ∨ ¬P) {n q : ℕ} (hn : 2 ≤ n)
    (J : ConeTree n → Coordinates q) : coneRayImages em hn (coneCentered J)=coneRayImages em hn J := by
  funext i j
  change (J (includeProjective (clusterPoint em hn i)) j-J (origin n) j)-
      (J (includeProjective (star em hn)) j-J (origin n) j)=
    J (includeProjective (clusterPoint em hn i)) j-J (includeProjective (star em hn)) j
  ring

theorem projective_affine_congruence_iff_gram
    (em : ∀ P : Prop, P ∨ ¬P) {n q : ℕ} (hn : 2 ≤ n)
    (f g : ProjectiveTree n → Coordinates q) (hf : PreservesFullCells f) (hg : PreservesFullCells g) :
    (∃ T : Coordinates q ≃ₗ[CutReal] Coordinates q,
      PreservesPairing T ∧ ∀ x, g x=g (star em hn)+T (f x-f (star em hn))) ↔
    (∀ i j, gram (rayImages em hn (projectiveCentered em hn f)) i j=
      gram (rayImages em hn (projectiveCentered em hn g)) i j) := by
  rw [← projective_ambient_congruence_iff_gram em hn _ _
    (projectiveCentered_full_cells em hn f hf) (projectiveCentered_full_cells em hn g hg)
    (projectiveCentered_star em hn f) (projectiveCentered_star em hn g)]
  constructor
  · rintro ⟨T,hT,hfg⟩
    refine ⟨T,hT,?_⟩
    intro x
    change T (f x-f (star em hn))=g x-g (star em hn)
    rw [hfg x]
    funext j
    simp only [Pi.sub_apply,Pi.add_apply]
    ring
  · rintro ⟨T,hT,hfg⟩
    refine ⟨T,hT,?_⟩
    intro x
    have h := hfg x
    change T (f x-f (star em hn))=g x-g (star em hn) at h
    rw [h]
    funext j
    simp only [Pi.sub_apply,Pi.add_apply]
    ring

theorem cone_affine_congruence_iff_gram
    (em : ∀ P : Prop, P ∨ ¬P) {n q : ℕ} (hn : 2 ≤ n)
    (J K : ConeTree n → Coordinates q) (hJ : PreservesFullConeCells J) (hK : PreservesFullConeCells K) :
    (∃ T : Coordinates q ≃ₗ[CutReal] Coordinates q,
      PreservesPairing T ∧ ∀ x, K x=K (origin n)+T (J x-J (origin n))) ↔
    (∀ i j, gram (coneRayImages em hn J) i j=gram (coneRayImages em hn K) i j) := by
  have hiff := cone_ambient_congruence_iff_gram em hn (coneCentered J) (coneCentered K)
    (coneCentered_full_cells J hJ) (coneCentered_full_cells K hK)
    (coneCentered_origin J) (coneCentered_origin K)
  rw [coneRayImages_centered,coneRayImages_centered] at hiff
  rw [← hiff]
  constructor
  · rintro ⟨T,hT,hJK⟩
    refine ⟨T,hT,?_⟩
    intro x
    change T (J x-J (origin n))=K x-K (origin n)
    rw [hJK x]
    funext j
    simp only [Pi.sub_apply,Pi.add_apply]
    ring
  · rintro ⟨T,hT,hJK⟩
    refine ⟨T,hT,?_⟩
    intro x
    have h := hJK x
    change T (J x-J (origin n))=K x-K (origin n) at h
    rw [h]
    funext j
    simp only [Pi.sub_apply,Pi.add_apply]
    ring

theorem projective_affine_leaf_action
    (em : ∀ P : Prop, P ∨ ¬P) {n q : ℕ} (hn : 2 ≤ n)
    (f : ProjectiveTree n → Coordinates q) (hf : PreservesFullCells f) (σ : Equiv.Perm (Fin n))
    (hσ : PSDPermutations.Invariant (gram (rayImages em hn (projectiveCentered em hn f))) (indexPermutation σ))
    (x : ProjectiveTree n) :
    f (NormalizedTreeSymmetry.projectiveRelabel σ x)=f (star em hn)+
      projectiveLeafAction em hn (projectiveCentered em hn f) σ hσ (f x-f (star em hn)) := by
  have h := projectiveLeafAction_equivariant em hn (projectiveCentered em hn f)
    (projectiveCentered_full_cells em hn f hf) (projectiveCentered_star em hn f) σ hσ x
  change projectiveLeafAction em hn (projectiveCentered em hn f) σ hσ (f x-f (star em hn))=
    f (NormalizedTreeSymmetry.projectiveRelabel σ x)-f (star em hn) at h
  rw [h]
  funext j
  simp only [Pi.sub_apply,Pi.add_apply]
  ring

theorem cone_affine_leaf_action
    (em : ∀ P : Prop, P ∨ ¬P) {n q : ℕ} (hn : 2 ≤ n)
    (J : ConeTree n → Coordinates q) (hJ : PreservesFullConeCells J) (σ : Equiv.Perm (Fin n))
    (hσ : PSDPermutations.Invariant (gram (coneRayImages em hn (coneCentered J))) (indexPermutation σ))
    (x : ConeTree n) :
    J (coneRelabel σ x)=J (origin n)+
      coneLeafAction em hn (coneCentered J) (coneCentered_full_cells J hJ)
        (coneCentered_origin J) σ hσ (J x-J (origin n)) := by
  have h := coneLeafAction_equivariant em hn (coneCentered J)
    (coneCentered_full_cells J hJ) (coneCentered_origin J) σ hσ x
  change coneLeafAction em hn (coneCentered J) (coneCentered_full_cells J hJ)
      (coneCentered_origin J) σ hσ (J x-J (origin n))=J (coneRelabel σ x)-J (origin n) at h
  rw [h]
  funext j
  simp only [Pi.sub_apply,Pi.add_apply]
  ring

end PHI1Paper.TreeAmbientNormalization
