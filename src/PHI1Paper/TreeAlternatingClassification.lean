module

public import PHI1Paper.TreeAlternatingOrbits
public import PHI1Paper.TreeFullSymmetry

@[expose] public section

/-! # Sharp alternating-group dimensions and rigidity on the actual trees -/

namespace PHI1Paper.TreeAlternatingClassification

open PhiMeans.ChoiceFree PHI1ACFree PHI1Choice.FiniteGram PSDGram
open SourceCentering SourceConeMetric GeneralTreeGram TreeRayPoints
open ProjectiveGramClassification GeneralConeGram ConeAxis ConeGramClassification
open ProperTreeSymmetry TreeEquivariantExistence FiniteOrthogonalCongruence
open FiniteEvenPermutations TreeAlternatingOrbits TreeFullSymmetry

local instance (priority := 3000) leafGroup (n : ℕ) : Group (Equiv.Perm (Fin n)) :=
  leafPermutationGroup n

theorem projective_alternating_realization_iff_full
    (em : ∀ P : Prop, P ∨ ¬P) {n q : ℕ} (hn : 3≤n) (M : ProperMatrix n) :
    ProjectiveEquivariantRealization em (by omega : 2≤n) (alternating n) M q ↔
      ProjectiveEquivariantRealization em (by omega : 2≤n) (fullLeafGroup n) M q := by
  rw [projective_equivariant_realization_iff,projective_equivariant_realization_iff]
  constructor
  · rintro ⟨hPSD,hR,hC,hNo,hInv⟩
    exact ⟨hPSD,hR,hC,hNo,fun σ =>
      full_invariance_of_alternating hn M hPSD.1 (fun τ hτ => hInv ⟨τ,hτ⟩) σ.val⟩
  · rintro ⟨hPSD,hR,hC,hNo,hInv⟩
    exact ⟨hPSD,hR,hC,hNo,fun σ => hInv ⟨σ.val,True.intro⟩⟩

theorem cone_alternating_realization_iff_full
    (em : ∀ P : Prop, P ∨ ¬P) {n q : ℕ} (hn : 3≤n) (M : ProperMatrix n) :
    ConeEquivariantRealization em (by omega : 2≤n) (alternating n) M q ↔
      ConeEquivariantRealization em (by omega : 2≤n) (fullLeafGroup n) M q := by
  rw [cone_equivariant_realization_iff,cone_equivariant_realization_iff]
  constructor
  · rintro ⟨hPSD,hR,hC,hNo,hInv⟩
    exact ⟨hPSD,hR,hC,hNo,fun σ =>
      full_invariance_of_alternating hn M hPSD.1 (fun τ hτ => hInv ⟨τ,hτ⟩) σ.val⟩
  · rintro ⟨hPSD,hR,hC,hNo,hInv⟩
    exact ⟨hPSD,hR,hC,hNo,fun σ => hInv ⟨σ.val,True.intro⟩⟩

theorem projective_alternating_feasible_iff
    (em : ∀ P : Prop, P ∨ ¬P) {n q : ℕ} (hn : 3≤n) :
    ProjectiveGroupFeasible em (by omega : 2≤n) (alternating n) q ↔ n.choose 2-1≤q := by
  rw [← projective_fully_symmetric_feasible_iff em (by omega : 2≤n)]
  exact ⟨fun ⟨M,hM⟩ => ⟨M,(projective_alternating_realization_iff_full em hn M).mp hM⟩,
    fun ⟨M,hM⟩ => ⟨M,(projective_alternating_realization_iff_full em hn M).mpr hM⟩⟩

theorem cone_alternating_feasible_iff
    (em : ∀ P : Prop, P ∨ ¬P) {n q : ℕ} (hn : 3≤n) :
    ConeGroupFeasible em (by omega : 2≤n) (alternating n) q ↔ n.choose 2≤q := by
  rw [← cone_fully_symmetric_feasible_iff em (by omega : 2≤n)]
  exact ⟨fun ⟨M,hM⟩ => ⟨M,(cone_alternating_realization_iff_full em hn M).mp hM⟩,
    fun ⟨M,hM⟩ => ⟨M,(cone_alternating_realization_iff_full em hn M).mpr hM⟩⟩

theorem minimal_projective_alternating_matrix
    (em : ∀ P : Prop, P ∨ ¬P) {n : ℕ} (hn : 3≤n) (M : ProperMatrix n)
    (hM : ProjectiveEquivariantRealization em (by omega : 2≤n)
      (alternating n) M (n.choose 2-1)) :
    M=CanonicalSourceEmbedding.matrix em (by omega : 2≤n) :=
  minimal_projective_realization_matrix em (by omega) M
    ((projective_alternating_realization_iff_full em hn M).mp hM)

theorem minimal_cone_alternating_matrix
    (em : ∀ P : Prop, P ∨ ¬P) {n : ℕ} (hn : 3≤n) (M : ProperMatrix n)
    (hM : ConeEquivariantRealization em (by omega : 2≤n)
      (alternating n) M (n.choose 2)) :
    M=CanonicalSourceEmbedding.matrix em (by omega : 2≤n) :=
  minimal_cone_realization_matrix em (by omega) M
    ((cone_alternating_realization_iff_full em hn M).mp hM)

theorem minimal_projective_alternating_congruence
    (em : ∀ P : Prop, P ∨ ¬P) {n : ℕ} (hn : 3≤n)
    (f g : ProjectiveTree n → Coordinates (n.choose 2-1))
    (hfi : Function.Injective f) (hgi : Function.Injective g)
    (hf : PreservesFullCells f) (hg : PreservesFullCells g)
    (hf0 : f (star em (by omega : 2≤n))=0) (hg0 : g (star em (by omega : 2≤n))=0)
    (hfInv : ∀ σ : Equiv.Perm (Fin n), Even σ →
      PSDPermutations.Invariant (gram (rayImages em (by omega : 2≤n) f)) (indexPermutation σ))
    (hgInv : ∀ σ : Equiv.Perm (Fin n), Even σ →
      PSDPermutations.Invariant (gram (rayImages em (by omega : 2≤n) g)) (indexPermutation σ)) :
    ∃ T : Coordinates (n.choose 2-1) ≃ₗ[CutReal] Coordinates (n.choose 2-1),
      PreservesPairing T ∧ ∀ x, T (f x)=g x :=
  minimal_projective_ambient_congruence em (by omega) f g hfi hgi hf hg hf0 hg0
    (full_invariance_of_alternating hn _ (fun _ _ => dot_comm _ _) hfInv)
    (full_invariance_of_alternating hn _ (fun _ _ => dot_comm _ _) hgInv)

theorem minimal_cone_alternating_congruence
    (em : ∀ P : Prop, P ∨ ¬P) {n : ℕ} (hn : 3≤n)
    (J K : ConeTree n → Coordinates (n.choose 2))
    (hJi : Function.Injective J) (hKi : Function.Injective K)
    (hJ : PreservesFullConeCells J) (hK : PreservesFullConeCells K)
    (hJ0 : J (origin n)=0) (hK0 : K (origin n)=0)
    (hJInv : ∀ σ : Equiv.Perm (Fin n), Even σ →
      PSDPermutations.Invariant (gram (coneRayImages em (by omega : 2≤n) J)) (indexPermutation σ))
    (hKInv : ∀ σ : Equiv.Perm (Fin n), Even σ →
      PSDPermutations.Invariant (gram (coneRayImages em (by omega : 2≤n) K)) (indexPermutation σ)) :
    ∃ T : Coordinates (n.choose 2) ≃ₗ[CutReal] Coordinates (n.choose 2),
      PreservesPairing T ∧ ∀ x, T (J x)=K x :=
  minimal_cone_ambient_congruence em (by omega) J K hJi hKi hJ hK hJ0 hK0
    (full_invariance_of_alternating hn _ (fun _ _ => dot_comm _ _) hJInv)
    (full_invariance_of_alternating hn _ (fun _ _ => dot_comm _ _) hKInv)

end PHI1Paper.TreeAlternatingClassification
