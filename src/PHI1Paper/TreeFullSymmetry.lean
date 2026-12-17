module

public import PHI1Paper.TreeThreeLeafSymmetry
public import PHI1Paper.TreeClusterSaturation
public import PHI1Paper.CanonicalSourceEmbedding
public import PHI1Paper.TwoLeafSpaces

@[expose] public section

/-! # The sharp fully symmetric tree theorem in every target dimension

The lower bound, canonical upper bound, and contained-pair saturation are
assembled on the actual tree source. Both the projective and full-cone
statements include n=2 and use an actual coherent orthogonal representation
of the complete leaf-permutation group.
-/

namespace PHI1Paper.TreeFullSymmetry

open PhiMeans.ChoiceFree PHI1ACFree
open PHI1Choice.FiniteGram PSDGram
open SourceCentering SourceConeMetric SourceMetric
open ProperTreeCoordinates GeneralTreeGram TreeRayPoints ProjectiveGramClassification
open GeneralConeGram ConeAxis ConeGramClassification ConeFiniteGram ConeRankShift
open ProperTreeSymmetry TreeEquivariantExistence SharpGramFactor
open TreePairGramSource TreeClusterSaturation FiniteOrthogonalCongruence
open ProjectiveAmbientClassification ConeAmbientClassification

local instance (priority := 3000) leafGroup (n : ℕ) : Group (Equiv.Perm (Fin n)) :=
  leafPermutationGroup n

/-- The complete actual leaf-permutation group, using the recursive group laws. -/
def fullLeafGroup (n : ℕ) : Subgroup (Equiv.Perm (Fin n)) where
  carrier := fun _ => True
  one_mem' := True.intro
  mul_mem' := fun _ _ => True.intro
  inv_mem' := fun _ => True.intro

theorem matrix_rank_lower_bound (em : ∀ P : Prop, P ∨ ¬P)
    {n q : ℕ} (hn : 2≤n) (M : ProperMatrix n)
    (hPSD : PositiveSemidefinite M) (hCompat : CompatibleEntries M)
    (hNo : NoCompatibleCollisions M)
    (hInv : ∀ σ : Equiv.Perm (Fin n), PSDPermutations.Invariant M (indexPermutation σ))
    (hRank : RankAtMost M q) : n.choose 2-1≤q := by
  by_cases hn2 : n=2
  · subst n
    exact Nat.zero_le q
  · obtain ⟨v,hv⟩ := exists_factor_of_rank_bound em M hPSD hRank
    have he : gram v=M := funext (fun i => funext (hv i))
    apply TreeThreeLeafSymmetry.fully_symmetric_pair_dimension_lower_bound em (by omega) v
    · rwa [he]
    · rwa [he]
    · rwa [he]

theorem canonical_matrix_hasRank (em : ∀ P : Prop, P ∨ ¬P)
    {n : ℕ} (hn : 2≤n) :
    HasRank (CanonicalSourceEmbedding.matrix em hn) (n.choose 2-1) := by
  have h := CanonicalSourceEmbedding.matrix_valid_and_rank_bound em hn
  refine ⟨h.2.1,?_⟩
  intro k hk hr
  exact Nat.not_le_of_lt hk (matrix_rank_lower_bound em hn _ h.1 h.2.2.1 h.2.2.2
    (CanonicalSourceEmbedding.matrix_invariant em hn) hr)

/-- At the smallest possible rank, the whole proper-cluster matrix is
the actual canonical source matrix, not merely its pair principal submatrix. -/
theorem minimal_matrix_eq_canonical (em : ∀ P : Prop, P ∨ ¬P)
    {n : ℕ} (hn : 2≤n) (M : ProperMatrix n)
    (hPSD : PositiveSemidefinite M) (hCompat : CompatibleEntries M)
    (hNo : NoCompatibleCollisions M)
    (hInv : ∀ σ : Equiv.Perm (Fin n), PSDPermutations.Invariant M (indexPermutation σ))
    (hRank : RankAtMost M (n.choose 2-1)) : M=CanonicalSourceEmbedding.matrix em hn := by
  by_cases hn2 : n=2
  · subst n
    funext i
    exact (TwoLeafSpaces.no_proper_cluster_two i).elim
  · have hn3 : 3≤n := by omega
    have hq : n.choose 2-1<n.choose 2 := by
      have hp := Nat.choose_pos hn
      omega
    obtain ⟨v,hv⟩ := exists_factor_of_rank_bound em M hPSD hRank
    have he : gram v=M := funext (fun i => funext (hv i))
    have hvc : CompatibleEntries (gram v) := by rwa [he]
    have hvn : NoCompatibleCollisions (gram v) := by rwa [he]
    have hvi : ∀ σ : Equiv.Perm (Fin n),
        PSDPermutations.Invariant (gram v) (indexPermutation σ) := by rwa [he]
    have hc := CanonicalSourceEmbedding.matrix_valid_and_rank_bound em hn
    obtain ⟨w,hw⟩ := exists_factor_of_rank_bound em _ hc.1 hc.2.1
    have hew : gram w=CanonicalSourceEmbedding.matrix em hn := funext (fun i => funext (hw i))
    have hwc : CompatibleEntries (gram w) := by rw [hew]; exact hc.2.2.1
    have hwn : NoCompatibleCollisions (gram w) := by rw [hew]; exact hc.2.2.2
    have hwi : ∀ σ : Equiv.Perm (Fin n),
        PSDPermutations.Invariant (gram w) (indexPermutation σ) := by
      rw [hew]
      exact CanonicalSourceEmbedding.matrix_invariant em hn
    have hcanv := TreeThreeLeafSymmetry.fully_symmetric_pair_gram_rigid em hn3 v hvc hvn hvi hq
    have hcanw := TreeThreeLeafSymmetry.fully_symmetric_pair_gram_rigid em hn3 w hwc hwn hwi hq
    have hfull := full_gram_determined_by_pair_gram hn3 v w hvc hwc hcanv
      (fun i j => (hcanv i j).trans (hcanw i j).symm)
    funext i j
    exact (hv i j).symm.trans ((hfull i j).trans (hw i j))

/-- Exact fully symmetric projective feasibility, with a coherent target action. -/
theorem projective_fully_symmetric_feasible_iff (em : ∀ P : Prop, P ∨ ¬P)
    {n q : ℕ} (hn : 2≤n) :
    ProjectiveGroupFeasible em hn (fullLeafGroup n) q ↔ n.choose 2-1≤q := by
  constructor
  · rintro ⟨M,hM⟩
    obtain ⟨hPSD,hRank,hCompat,hNo,hInv⟩ :=
      (projective_equivariant_realization_iff em hn (fullLeafGroup n) M).mp hM
    exact matrix_rank_lower_bound em hn M hPSD hCompat hNo
      (fun σ => hInv ⟨σ,True.intro⟩) hRank
  · intro hq
    have h := CanonicalSourceEmbedding.matrix_valid_and_rank_bound em hn
    refine ⟨CanonicalSourceEmbedding.matrix em hn,
      (projective_equivariant_realization_iff em hn (fullLeafGroup n) _).mpr
        ⟨h.1,rankAtMost_mono _ hq h.2.1,h.2.2.1,h.2.2.2,?_⟩⟩
    exact fun σ => CanonicalSourceEmbedding.matrix_invariant em hn σ.val

/-- Exact fully symmetric cone feasibility; the height axis adds one dimension. -/
theorem cone_fully_symmetric_feasible_iff (em : ∀ P : Prop, P ∨ ¬P)
    {n q : ℕ} (hn : 2≤n) :
    ConeGroupFeasible em hn (fullLeafGroup n) q ↔ n.choose 2≤q := by
  have hp := Nat.choose_pos hn
  cases q with
  | zero =>
    constructor
    · intro h
      exact (no_zero_dimensional_group_cone em hn (fullLeafGroup n) h).elim
    · intro h
      exact False.elim (Nat.not_le_of_lt hp h)
  | succ q =>
    have hN : n.choose 2-1+1=n.choose 2 := Nat.sub_add_cancel (Nat.succ_le_of_lt hp)
    constructor
    · intro h
      have hq := (projective_fully_symmetric_feasible_iff em hn).mp
        ((group_feasibility_shift em hn (fullLeafGroup n)).mp h)
      have hs := Nat.succ_le_succ hq
      change n.choose 2-1+1≤q+1 at hs
      rw [hN] at hs
      exact hs
    · intro h
      apply (group_feasibility_shift em hn (fullLeafGroup n)).mpr
      apply (projective_fully_symmetric_feasible_iff em hn).mpr
      apply Nat.le_of_succ_le_succ
      change n.choose 2-1+1≤q+1
      rw [hN]
      exact h

theorem minimal_projective_realization_matrix (em : ∀ P : Prop, P ∨ ¬P)
    {n : ℕ} (hn : 2≤n) (M : ProperMatrix n)
    (hM : ProjectiveEquivariantRealization em hn (fullLeafGroup n) M (n.choose 2-1)) :
    M=CanonicalSourceEmbedding.matrix em hn := by
  obtain ⟨hPSD,hRank,hCompat,hNo,hInv⟩ :=
    (projective_equivariant_realization_iff em hn (fullLeafGroup n) M).mp hM
  exact minimal_matrix_eq_canonical em hn M hPSD hCompat hNo
    (fun σ => hInv ⟨σ,True.intro⟩) hRank

theorem minimal_cone_realization_matrix (em : ∀ P : Prop, P ∨ ¬P)
    {n : ℕ} (hn : 2≤n) (M : ProperMatrix n)
    (hM : ConeEquivariantRealization em hn (fullLeafGroup n) M (n.choose 2)) :
    M=CanonicalSourceEmbedding.matrix em hn := by
  have he : n.choose 2=(n.choose 2-1)+1 := by
    have hp := Nat.choose_pos hn
    omega
  rw [he] at hM
  exact minimal_projective_realization_matrix em hn M
    ((prescribed_group_dimension_shift em hn (fullLeafGroup n) M).mp hM)

theorem minimal_projective_ambient_congruence (em : ∀ P : Prop, P ∨ ¬P)
    {n : ℕ} (hn : 2≤n)
    (f g : ProjectiveTree n → Coordinates (n.choose 2-1))
    (hfi : Function.Injective f) (hgi : Function.Injective g)
    (hf : PreservesFullCells f) (hg : PreservesFullCells g)
    (hf0 : f (star em hn)=0) (hg0 : g (star em hn)=0)
    (hfInv : ∀ σ : Equiv.Perm (Fin n),
      PSDPermutations.Invariant (gram (rayImages em hn f)) (indexPermutation σ))
    (hgInv : ∀ σ : Equiv.Perm (Fin n),
      PSDPermutations.Invariant (gram (rayImages em hn g)) (indexPermutation σ)) :
    ∃ T : Coordinates (n.choose 2-1) ≃ₗ[CutReal] Coordinates (n.choose 2-1),
      PreservesPairing T ∧ ∀ x, T (f x)=g x := by
  have hF := (exists_actual_injective_full_cell_map_iff em hn (gram (rayImages em hn f))).mp
    ⟨f,hfi,hf,hf0,fun _ _ => rfl⟩
  have hG := (exists_actual_injective_full_cell_map_iff em hn (gram (rayImages em hn g))).mp
    ⟨g,hgi,hg,hg0,fun _ _ => rfl⟩
  have hfe := minimal_matrix_eq_canonical em hn _ hF.1 hF.2.2.1 hF.2.2.2 hfInv hF.2.1
  have hge := minimal_matrix_eq_canonical em hn _ hG.1 hG.2.2.1 hG.2.2.2 hgInv hG.2.1
  apply (projective_ambient_congruence_iff_gram em hn f g hf hg hf0 hg0).mpr
  intro i j
  exact congrFun (congrFun (hfe.trans hge.symm) i) j

theorem minimal_cone_ambient_congruence (em : ∀ P : Prop, P ∨ ¬P)
    {n : ℕ} (hn : 2≤n)
    (J K : ConeTree n → Coordinates (n.choose 2))
    (hJi : Function.Injective J) (hKi : Function.Injective K)
    (hJ : PreservesFullConeCells J) (hK : PreservesFullConeCells K)
    (hJ0 : J (origin n)=0) (hK0 : K (origin n)=0)
    (hJInv : ∀ σ : Equiv.Perm (Fin n),
      PSDPermutations.Invariant (gram (coneRayImages em hn J)) (indexPermutation σ))
    (hKInv : ∀ σ : Equiv.Perm (Fin n),
      PSDPermutations.Invariant (gram (coneRayImages em hn K)) (indexPermutation σ)) :
    ∃ T : Coordinates (n.choose 2) ≃ₗ[CutReal] Coordinates (n.choose 2),
      PreservesPairing T ∧ ∀ x, T (J x)=K x := by
  have hF := (exists_actual_injective_full_cone_map_iff em hn (gram (coneRayImages em hn J))).mp
    ⟨J,hJi,hJ,hJ0,fun _ _ => rfl⟩
  have hG := (exists_actual_injective_full_cone_map_iff em hn (gram (coneRayImages em hn K))).mp
    ⟨K,hKi,hK,hK0,fun _ _ => rfl⟩
  have he : n.choose 2=(n.choose 2-1)+1 := by
    have hp := Nat.choose_pos hn
    omega
  have hrF : RankAtMost (gram (coneRayImages em hn J)) (n.choose 2-1) := by
    apply (augmented_rankAtMost_succ_iff em hn _).mp
    rw [← he]
    exact hF.2.1
  have hrG : RankAtMost (gram (coneRayImages em hn K)) (n.choose 2-1) := by
    apply (augmented_rankAtMost_succ_iff em hn _).mp
    rw [← he]
    exact hG.2.1
  have hfe := minimal_matrix_eq_canonical em hn _ hF.1 hF.2.2.1 hF.2.2.2 hJInv hrF
  have hge := minimal_matrix_eq_canonical em hn _ hG.1 hG.2.2.1 hG.2.2.2 hKInv hrG
  apply (cone_ambient_congruence_iff_gram em hn J K hJ hK hJ0 hK0).mpr
  intro i j
  exact congrFun (congrFun (hfe.trans hge.symm) i) j

end PHI1Paper.TreeFullSymmetry
