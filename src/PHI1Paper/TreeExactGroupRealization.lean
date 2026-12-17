module

public import PHI1Paper.TreeOrbitColorMatrix
public import PHI1Paper.PositiveDefinitePerturbation

@[expose] public section

/-! # Exactly realizable leaf groups in unrestricted finite dimension

Distinct literal integer orbit colours, a rational positive perturbation,
and the actual full-cell Gram classification give both directions.  The
construction returns actual injective source maps with coherent ambient
orthogonal actions, and their exact available leaf groups are proved.
-/

namespace PHI1Paper.TreeExactGroupRealization

open PhiMeans.ChoiceFree PHI1ACFree BracketedReal
open PHI1Choice.FiniteGram PSDGram
open SourceCentering SourceConeMetric ProperTreeCoordinates ProperTreeSymmetry
open GeneralTreeGram TreeRayPoints ProjectiveGramClassification
open GeneralConeGram ConeAxis ConeGramClassification
open ConeAmbientClassification
open TreeEquivariantExistence TreeFreePairClosure SharpGramFactor
open FiniteOrthogonalCongruence TreeTopologicalEmbeddings CutCompactEmbedding

local instance : IsOrderedRing CutReal := CutScalars.orderedRing
local instance (priority := 3000) leafGroup (n : ℕ) : Group (Equiv.Perm (Fin n)) :=
  leafPermutationGroup n

theorem perturb_stabilizer
    (em : ∀ P : Prop, P ∨ ¬P) {n : ℕ} (B : ProperMatrix n)
    (δ : CutReal) (hδ : δ≠0) :
    TreeGramStabilizers.stabilizer
      (fun i j => ProperCompletionRank.matrix n i j+δ*B i j)=
      TreeGramStabilizers.stabilizer B := by
  obtain ⟨t,ht⟩ := cut_inverse_witness em δ hδ
  apply Subgroup.ext
  intro σ
  constructor
  · intro h i j
    change B (indexPermutation σ i) (indexPermutation σ j)=B i j
    have he := h i j
    change ProperCompletionRank.matrix n (indexPermutation σ i) (indexPermutation σ j)+
      δ*B (indexPermutation σ i) (indexPermutation σ j)=
      ProperCompletionRank.matrix n i j+δ*B i j at he
    rw [ProperCompletionRank.matrix_invariant σ i j] at he
    have hh : δ*B (indexPermutation σ i) (indexPermutation σ j)=δ*B i j :=
      add_left_cancel he
    calc
      _ = (t*δ)*B (indexPermutation σ i) (indexPermutation σ j) := by rw [ht,one_mul]
      _ = t*(δ*B (indexPermutation σ i) (indexPermutation σ j)) := by ring
      _ = t*(δ*B i j) := congrArg (fun x => t*x) hh
      _ = (t*δ)*B i j := by ring
      _ = _ := by rw [ht,one_mul]
  · intro h i j
    have hh : B (indexPermutation σ i) (indexPermutation σ j)=B i j := h i j
    change ProperCompletionRank.matrix n (indexPermutation σ i) (indexPermutation σ j)+
      δ*B (indexPermutation σ i) (indexPermutation σ j)=
      ProperCompletionRank.matrix n i j+δ*B i j
    rw [ProperCompletionRank.matrix_invariant σ i j,hh]

theorem positive_matrix_no_collisions
    (em : ∀ P : Prop, P ∨ ¬P) {n : ℕ} (M : ProperMatrix n)
    (hp : ∀ a, a≠0 → 0<form M a a) : NoCompatibleCollisions M := by
  intro a b _ _ hz
  rcases em (a=b) with hab | hab
  · exact hab
  · have hnz : a-b≠0 := fun h => hab (sub_eq_zero.mp h)
    have hh := hp (a-b) hnz
    rw [hz] at hh
    exact False.elim ((lt_irrefl _) hh)

/-- The matrix and its exact group are conclusions of the construction. -/
theorem exists_positive_exact_matrix
    (em : ∀ P : Prop, P ∨ ¬P) {n : ℕ} (hn : 2≤n)
    (H : Subgroup (Equiv.Perm (Fin n))) :
    ∃ M : ProperMatrix n, PositiveSemidefinite M ∧ CompatibleEntries M ∧
      (∀ a, a≠0 → 0<form M a a) ∧
      HasRank M (ProperClusterIndex.size n) ∧ NoCompatibleCollisions M ∧
      TreeGramStabilizers.stabilizer M=orbitClosure H := by
  obtain ⟨B,hBs,hB0,hBG⟩ := TreeOrbitColorMatrix.exists_orbit_colour_matrix em H
  obtain ⟨δ,hδ,hp⟩ := PositiveDefinitePerturbation.exists_positive_rational_perturbation
    em (ProperCompletionRank.matrix n) (ProperCompletionRank.matrix_psd em hn).1
      (ProperCompletionRank.matrix_positive em hn) B
  let M : ProperMatrix n := fun i j => ProperCompletionRank.matrix n i j+
    ofBase δ*B i j
  have hs : Symmetric M := by
    intro i j
    change ProperCompletionRank.matrix n i j+ofBase δ*B i j=_
    rw [(ProperCompletionRank.matrix_psd em hn).1 i j,hBs i j]
  have hPSD : PositiveSemidefinite M := by
    refine ⟨hs,?_⟩
    intro a
    rcases em (a=0) with ha | ha
    · rw [ha,form_zero_left]
    · exact (hp a ha).le
  have hc : CompatibleEntries M := by
    intro i j hij
    change ProperCompletionRank.matrix n i j+ofBase δ*B i j=_
    rw [hB0 i j hij,mul_zero,_root_.add_zero]
    exact ProperCompletionRank.matrix_compatible i j hij
  refine ⟨M,hPSD,hc,hp,PositiveDefiniteFullRank.positiveDefinite_hasRank em M hp,
    positive_matrix_no_collisions em M hp,?_⟩
  exact (perturb_stabilizer em B (ofBase δ)
    (PositiveDefinitePerturbation.ofBase_positive hδ).ne').trans hBG

def ExactProjectiveRealization
    (em : ∀ P : Prop, P ∨ ¬P) {n : ℕ} (hn : 2≤n)
    (H : Subgroup (Equiv.Perm (Fin n))) (q : ℕ) : Prop :=
  ∃ M : ProperMatrix n, ProjectiveEquivariantRealization em hn H M q ∧
    TreeGramStabilizers.stabilizer M=H

def ExactConeRealization
    (em : ∀ P : Prop, P ∨ ¬P) {n : ℕ} (hn : 2≤n)
    (H : Subgroup (Equiv.Perm (Fin n))) (q : ℕ) : Prop :=
  ∃ M : ProperMatrix n, ConeEquivariantRealization em hn H M q ∧
    TreeGramStabilizers.stabilizer M=H

theorem projective_exact_implies_closed
    (em : ∀ P : Prop, P ∨ ¬P) {n q : ℕ} (hn : 2≤n)
    (H : Subgroup (Equiv.Perm (Fin n))) (h : ExactProjectiveRealization em hn H q) :
    orbitClosure H=H := by
  obtain ⟨M,hM,hG⟩ := h
  have hh := (projective_equivariant_realization_iff em hn H M).mp hM
  rw [← hG]
  exact compatible_stabilizer_closed em M hh.1.1 hh.2.2.1

theorem cone_exact_implies_closed
    (em : ∀ P : Prop, P ∨ ¬P) {n q : ℕ} (hn : 2≤n)
    (H : Subgroup (Equiv.Perm (Fin n))) (h : ExactConeRealization em hn H q) :
    orbitClosure H=H := by
  obtain ⟨M,hM,hG⟩ := h
  have hh := (cone_equivariant_realization_iff em hn H M).mp hM
  rw [← hG]
  exact compatible_stabilizer_closed em M hh.1.1 hh.2.2.1

theorem closed_projective_realization
    (em : ∀ P : Prop, P ∨ ¬P) {n : ℕ} (hn : 2≤n)
    (H : Subgroup (Equiv.Perm (Fin n))) (hH : orbitClosure H=H) :
    ExactProjectiveRealization em hn H (ProperClusterIndex.size n) := by
  obtain ⟨M,hPSD,hC,hp,hRank,hNo,hG⟩ := exists_positive_exact_matrix em hn H
  have hG' : TreeGramStabilizers.stabilizer M=H := hG.trans hH
  refine ⟨M,?_,hG'⟩
  apply (projective_equivariant_realization_iff em hn H M).mpr
  refine ⟨hPSD,hRank.1,hC,hNo,?_⟩
  intro σ
  have hmem : σ.val∈TreeGramStabilizers.stabilizer M := by rw [hG']; exact σ.property
  exact hmem

theorem closed_cone_realization
    (em : ∀ P : Prop, P ∨ ¬P) {n : ℕ} (hn : 2≤n)
    (H : Subgroup (Equiv.Perm (Fin n))) (hH : orbitClosure H=H) :
    ExactConeRealization em hn H (ProperClusterIndex.size n+1) := by
  obtain ⟨M,hM,hG⟩ := closed_projective_realization em hn H hH
  exact ⟨M,(prescribed_group_dimension_shift em hn H M).mpr hM,hG⟩

theorem projective_exact_group_iff_closed
    (em : ∀ P : Prop, P ∨ ¬P) {n : ℕ} (hn : 2≤n)
    (H : Subgroup (Equiv.Perm (Fin n))) :
    (∃ q : ℕ, ExactProjectiveRealization em hn H q) ↔ orbitClosure H=H := by
  constructor
  · rintro ⟨q,hq⟩
    exact projective_exact_implies_closed em hn H hq
  · intro h
    exact ⟨ProperClusterIndex.size n,closed_projective_realization em hn H h⟩

theorem cone_exact_group_iff_closed
    (em : ∀ P : Prop, P ∨ ¬P) {n : ℕ} (hn : 2≤n)
    (H : Subgroup (Equiv.Perm (Fin n))) :
    (∃ q : ℕ, ExactConeRealization em hn H q) ↔ orbitClosure H=H := by
  constructor
  · rintro ⟨q,hq⟩
    exact cone_exact_implies_closed em hn H hq
  · intro h
    exact ⟨ProperClusterIndex.size n+1,closed_cone_realization em hn H h⟩

theorem closed_projective_dimension_formula
    (em : ∀ P : Prop, P ∨ ¬P) {n : ℕ} (hn : 2≤n)
    (H : Subgroup (Equiv.Perm (Fin n))) (hH : orbitClosure H=H) :
    ExactProjectiveRealization em hn H (2^n-n-2) := by
  rw [← ProperClusterIndex.size_eq hn]
  exact closed_projective_realization em hn H hH

theorem closed_cone_dimension_formula
    (em : ∀ P : Prop, P ∨ ¬P) {n : ℕ} (hn : 2≤n)
    (H : Subgroup (Equiv.Perm (Fin n))) (hH : orbitClosure H=H) :
    ExactConeRealization em hn H ((2^n-n-2)+1) := by
  rw [← ProperClusterIndex.size_eq hn]
  exact closed_cone_realization em hn H hH

theorem projective_exact_available_group
    (em : ∀ P : Prop, P ∨ ¬P) {n q : ℕ} (hn : 2≤n)
    (H : Subgroup (Equiv.Perm (Fin n))) (h : ExactProjectiveRealization em hn H q) :
    ∃ f : ProjectiveTree n → Coordinates q,
      Function.Injective f ∧ PreservesFullCells f ∧ f (star em hn)=0 ∧
      IsCutEmbedding (TreeSourceCompactness.projectiveDistanceData n) CutEuclidean.distanceData f ∧
      ∀ σ : Equiv.Perm (Fin n), σ∈H ↔
        ∃ T : Coordinates q ≃ₗ[CutReal] Coordinates q,
          PreservesPairing T ∧ ∀ x, T (f x)=f (NormalizedTreeSymmetry.projectiveRelabel σ x) := by
  obtain ⟨M,⟨f,hi,hf,hs,hM,ρ,hρ⟩,hG⟩ := h
  refine ⟨f,hi,hf,hs,projective_full_cell_injective_embedding em hn f hf hi,?_⟩
  intro σ
  have he : gram (rayImages em hn f)=M := funext (fun i => funext (hM i))
  rw [← hG,← he]
  exact TreeGramStabilizers.projective_mem_stabilizer_iff_available em hn f hf hs σ

theorem cone_exact_available_group
    (em : ∀ P : Prop, P ∨ ¬P) {n q : ℕ} (hn : 2≤n)
    (H : Subgroup (Equiv.Perm (Fin n))) (h : ExactConeRealization em hn H q) :
    ∃ J : ConeTree n → Coordinates q,
      Function.Injective J ∧ PreservesFullConeCells J ∧ J (origin n)=0 ∧
      IsCutEmbedding (SourceEuclidean.treeDistanceData n) CutEuclidean.distanceData J ∧
      ∀ σ : Equiv.Perm (Fin n), σ∈H ↔
        ∃ T : Coordinates q ≃ₗ[CutReal] Coordinates q,
          PreservesPairing T ∧ ∀ x, T (J x)=J (coneRelabel σ x) := by
  obtain ⟨M,⟨J,hi,hJ,hJ0,hM,ρ,hρ⟩,hG⟩ := h
  refine ⟨J,hi,hJ,hJ0,cone_full_cell_injective_embedding em hn J hJ hi,?_⟩
  intro σ
  have he : gram (coneRayImages em hn J)=M := funext (fun i => funext (hM i))
  rw [← hG,← he]
  exact TreeGramStabilizers.cone_mem_stabilizer_iff_available em hn J hJ hJ0 σ

end PHI1Paper.TreeExactGroupRealization
