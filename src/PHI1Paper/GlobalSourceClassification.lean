module

public import PHI1Paper.GlobalSourceIsometries
public import PHI1Paper.TreeFullSymmetry

@[expose] public section

/-! # Exact dimensions and automatic symmetry of global source isometries

Every global chord isometry has the canonical Gram data, whether symmetry
was prescribed or not. Thus its target dimension and its entire congruence
class are determined, and every leaf permutation has a coherent orthogonal
extension fixing the unused complement.
-/

namespace PHI1Paper.GlobalSourceClassification

open PhiMeans.ChoiceFree PHI1ACFree
open PHI1Choice.FiniteGram PSDGram
open SourceCentering SourceConeMetric
open GeneralTreeGram TreeRayPoints ProjectiveGramClassification
open GeneralConeGram ConeAxis ConeGramClassification ConeFiniteGram ConeRankShift
open ProperTreeSymmetry FiniteOrthogonalCongruence ProjectiveAmbientClassification
open ConeAmbientClassification TreeAmbientNormalization TreeEquivariantExistence
open SharpGramFactor GlobalSourceIsometries TreeFullSymmetry

local instance (priority := 3000) leafGroup (n : ℕ) : Group (Equiv.Perm (Fin n)) :=
  leafPermutationGroup n

theorem canonical_augmented_hasRank (em : ∀ P : Prop, P ∨ ¬P)
    {n : ℕ} (hn : 2≤n) :
    HasRank (augmented (CanonicalSourceEmbedding.matrix em hn)) (n.choose 2) := by
  have h := augmented_hasRank em hn _ (canonical_matrix_hasRank em hn)
  have he : n.choose 2-1+1=n.choose 2 := by
    have hp := Nat.choose_pos hn
    omega
  rwa [he] at h

theorem projective_global_feasible_iff (em : ∀ P : Prop, P ∨ ¬P)
    {n q : ℕ} (hn : 2≤n) :
    (∃ f : ProjectiveTree n → Coordinates q, ProjectiveGlobal f) ↔ n.choose 2-1≤q := by
  constructor
  · rintro ⟨f,hf⟩
    let g := projectiveCentered em hn f
    have hg : ProjectiveGlobal g := (projectiveCentered_global_iff em hn f).mpr hf
    have h0 : g (star em hn)=0 := projectiveCentered_star em hn f
    have hM := (exists_actual_full_cell_map_iff em hn (CanonicalSourceEmbedding.matrix em hn)).mp
      ⟨g,projective_global_full_cells hg,h0,projective_gram_of_global em hn g hg h0⟩
    exact (rankAtMost_iff_of_hasRank _ (canonical_matrix_hasRank em hn)).mp hM.2.1
  · intro hq
    have hM := CanonicalSourceEmbedding.matrix_valid_and_rank_bound em hn
    obtain ⟨f,hf,h0,hGram⟩ :=
      (exists_actual_full_cell_map_iff em hn (CanonicalSourceEmbedding.matrix em hn)).mpr
        ⟨hM.1,rankAtMost_mono _ hq hM.2.1,hM.2.2.1⟩
    exact ⟨f,(projective_global_iff_canonical_gram em hn f hf h0).mpr hGram⟩

theorem cone_global_feasible_iff (em : ∀ P : Prop, P ∨ ¬P)
    {n q : ℕ} (hn : 2≤n) :
    (∃ J : ConeTree n → Coordinates q, ConeGlobal J) ↔ n.choose 2≤q := by
  constructor
  · rintro ⟨J,hJ⟩
    let K := coneCentered J
    have hK : ConeGlobal K := by
      intro x y
      exact (distance_sub_same _ _ _).trans (hJ x y)
    have h0 : K (origin n)=0 := coneCentered_origin J
    have hM := (exists_actual_full_cone_map_iff em hn (CanonicalSourceEmbedding.matrix em hn)).mp
      ⟨K,cone_global_full_cells hK,h0,cone_gram_of_global em hn K hK⟩
    exact (rankAtMost_iff_of_hasRank _ (canonical_augmented_hasRank em hn)).mp hM.2.1
  · intro hq
    have hM := CanonicalSourceEmbedding.matrix_valid_and_rank_bound em hn
    obtain ⟨J,hJ,h0,hGram⟩ :=
      (exists_actual_full_cone_map_iff em hn (CanonicalSourceEmbedding.matrix em hn)).mpr
        ⟨hM.1,rankAtMost_mono _ hq (canonical_augmented_hasRank em hn).1,hM.2.2.1⟩
    exact ⟨J,(cone_global_iff_canonical_gram em hn J hJ h0).mpr hGram⟩

theorem projective_global_automatic_full_symmetry (em : ∀ P : Prop, P ∨ ¬P)
    {n q : ℕ} (hn : 2≤n) (f : ProjectiveTree n → Coordinates q)
    (hf : ProjectiveGlobal f) (h0 : f (star em hn)=0) :
    ∃ ρ : fullLeafGroup n →* (Coordinates q ≃ₗ[CutReal] Coordinates q),
      (∀ σ, PreservesPairing (ρ σ)) ∧
      (∀ σ x, ρ σ (f x)=f (NormalizedTreeSymmetry.projectiveRelabel σ.val x)) ∧
      ∀ σ x, (∀ i, dot (rayImages em hn f i) x=0) → ρ σ x=x := by
  have hGram : gram (rayImages em hn f)=CanonicalSourceEmbedding.matrix em hn :=
    funext (fun i => funext (projective_gram_of_global em hn f hf h0 i))
  have hInv : ∀ σ : fullLeafGroup n,
      PSDPermutations.Invariant (gram (rayImages em hn f)) (indexPermutation σ.val) := by
    intro σ
    rw [hGram]
    exact CanonicalSourceEmbedding.matrix_invariant em hn σ.val
  refine ⟨projectiveRepresentation em hn f (fullLeafGroup n) hInv,
    projectiveRepresentation_pairing em hn f (fullLeafGroup n) hInv,
    projectiveRepresentation_equivariant em hn f (projective_global_full_cells hf) h0
      (fullLeafGroup n) hInv,?_⟩
  intro σ x hx
  exact projectiveLeafAction_fixes_orthogonal_complement em hn f σ.val (hInv σ) x hx

theorem cone_global_automatic_full_symmetry (em : ∀ P : Prop, P ∨ ¬P)
    {n q : ℕ} (hn : 2≤n) (J : ConeTree n → Coordinates q)
    (hJ : ConeGlobal J) (h0 : J (origin n)=0) :
    ∃ ρ : fullLeafGroup n →* (Coordinates q ≃ₗ[CutReal] Coordinates q),
      (∀ σ, PreservesPairing (ρ σ)) ∧
      ∀ σ x, ρ σ (J x)=J (coneRelabel σ.val x) := by
  have hGram : gram (coneRayImages em hn J)=CanonicalSourceEmbedding.matrix em hn :=
    funext (fun i => funext (cone_gram_of_global em hn J hJ i))
  have hInv : ∀ σ : fullLeafGroup n,
      PSDPermutations.Invariant (gram (coneRayImages em hn J)) (indexPermutation σ.val) := by
    intro σ
    rw [hGram]
    exact CanonicalSourceEmbedding.matrix_invariant em hn σ.val
  exact ⟨coneRepresentation em hn J (cone_global_full_cells hJ) h0 (fullLeafGroup n) hInv,
    coneRepresentation_pairing em hn J (cone_global_full_cells hJ) h0 (fullLeafGroup n) hInv,
    coneRepresentation_equivariant em hn J (cone_global_full_cells hJ) h0 (fullLeafGroup n) hInv⟩

end PHI1Paper.GlobalSourceClassification
