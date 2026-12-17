module
public import PHI1Paper.TreeOverlapTransitive
public import PHI1Paper.SupportedDimension

@[expose] public section

namespace PHI1Paper.TreeOverlapTransitive
open PhiMeans.ChoiceFree PHI1ACFree
open PHI1Choice.FiniteGram PSDGram
open ProperTreeCoordinates GeneralTreeGram TreeClusterSaturation
open ProperTreeSymmetry TreeEquivariantExistence SharpGramFactor TreeFullSymmetry
open BranchRestriction
attribute [local instance 3000] branchGroup
variable (em : ∀ P : Prop, P ∨ ¬ P) {n q : ℕ} (hn : 2≤n)
  (G : Subgroup (Equiv.Perm (Fin n))) (ho : OverlapTransitive G)

include ho in
theorem projective_overlap_iff :
    ProjectiveGroupFeasible em hn G q ↔ n.choose 2-1≤q := by
  constructor
  · rintro ⟨M,hM⟩
    obtain ⟨hp,hr,hc,hv,ha⟩ := (projective_equivariant_realization_iff em hn G _).mp hM
    by_cases hs : n≤3
    · by_cases h3 : n=3
      · subst n
        exact matrix_rank_lower_bound em hn M hp hc hv (three_leaf_invariance_full G ho M hp.1 hc ha) hr
      · have h2 : n=2 := by omega
        subst n
        exact Nat.zero_le _
    · obtain ⟨v,h⟩ := exists_factor_of_rank_bound em M hp hr
      have he : gram v=M := funext (fun i => funext (h i))
      rw [← he] at hc hv ha
      obtain ⟨b,hb⟩ := common_overlap_of_subgroup (by omega) G ho v ha
      exact common_overlap_dimension_lower_bound em (by omega) v hc hv b hb
  · intro hq
    have h := CanonicalSourceEmbedding.matrix_valid_and_rank_bound em hn
    exact ⟨_,(projective_equivariant_realization_iff em hn G _).mpr
      ⟨h.1,rankAtMost_mono _ hq h.2.1,h.2.2.1,h.2.2.2,
        fun σ => CanonicalSourceEmbedding.matrix_invariant em hn σ.val⟩⟩

include ho in
theorem cone_overlap_iff :
    ConeGroupFeasible em hn G q ↔ n.choose 2≤q := by
  have hp := Nat.choose_pos hn
  cases q with
  | zero =>
    constructor
    · intro h
      exact (no_zero_dimensional_group_cone em hn G h).elim
    · intro h
      exact (Nat.not_le_of_lt hp h).elim
  | succ q =>
    have hN : n.choose 2-1+1=n.choose 2 := Nat.sub_add_cancel (Nat.succ_le_of_lt hp)
    constructor
    · intro h
      have hq := (projective_overlap_iff em hn G ho).mp ((group_feasibility_shift em hn G).mp h)
      have hs := Nat.succ_le_succ hq
      change n.choose 2-1+1≤q+1 at hs
      rw [hN] at hs
      exact hs
    · intro h
      apply (group_feasibility_shift em hn G).mpr
      apply (projective_overlap_iff em hn G ho).mpr
      apply Nat.le_of_succ_le_succ
      change n.choose 2-1+1≤q+1
      rw [hN]
      exact h

include ho in
theorem overlap_minimal_rigid (M : ProperMatrix n)
    (hM : ProjectiveEquivariantRealization em hn G M (n.choose 2-1)) :
    M=CanonicalSourceEmbedding.matrix em hn := by
  obtain ⟨hPSD,hRank,hCompat,hNo,hInv⟩ :=
    (projective_equivariant_realization_iff em hn G M).mp hM
  by_cases hs : n≤3
  · by_cases h3 : n=3
    · subst n
      exact minimal_matrix_eq_canonical em hn M hPSD hCompat hNo
        (three_leaf_invariance_full G ho M hPSD.1 hCompat hInv) hRank
    · have h2 : n=2 := by omega
      subst n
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
    have hvi : ∀ σ : G,
        PSDPermutations.Invariant (gram v) (indexPermutation σ.val) := by rwa [he]
    obtain ⟨b,hb⟩ := common_overlap_of_subgroup hn3 G ho v hvi
    have hc := CanonicalSourceEmbedding.matrix_valid_and_rank_bound em hn
    obtain ⟨w,hw⟩ := exists_factor_of_rank_bound em _ hc.1 hc.2.1
    have hew : gram w=CanonicalSourceEmbedding.matrix em hn := funext (fun i => funext (hw i))
    have hwc : CompatibleEntries (gram w) := by rw [hew]; exact hc.2.2.1
    have hwn : NoCompatibleCollisions (gram w) := by rw [hew]; exact hc.2.2.2
    have hwi : ∀ σ : Equiv.Perm (Fin n),
        PSDPermutations.Invariant (gram w) (indexPermutation σ) := by
      rw [hew]
      exact CanonicalSourceEmbedding.matrix_invariant em hn
    have hcanv := common_overlap_pair_gram_rigid em (by omega) v hvc hvn b hb hq
    have hcanw := TreeThreeLeafSymmetry.fully_symmetric_pair_gram_rigid em hn3 w hwc hwn hwi hq
    have hfull := full_gram_determined_by_pair_gram hn3 v w hvc hwc hcanv
      (fun i j => (hcanv i j).trans (hcanw i j).symm)
    funext i j
    exact (hv i j).symm.trans ((hfull i j).trans (hw i j))


include ho in
theorem overlap_minimal_cone_rigid (M : ProperMatrix n)
    (hM : ConeEquivariantRealization em hn G M (n.choose 2)) :
    M=CanonicalSourceEmbedding.matrix em hn := by
  have h : n.choose 2-1+1=n.choose 2 := Nat.sub_add_cancel (Nat.choose_pos hn)
  apply overlap_minimal_rigid em hn G ho
  apply (prescribed_group_dimension_shift em hn G M).mp
  rw [h]
  exact hM

include ho in
include hn in
theorem supported_overlap_bound {k : ℕ} (hk : 2 ≤ k) (hkn : n ≤ k)
    (e : Fin n → Fin k) (he : Function.Injective e) (H : Subgroup (P k))
    (h : ContainsAction e G H) (hf : ProjectiveGroupFeasible em hk H q) :
    k-n+(n.choose 2-1) ≤ q := by
  obtain ⟨r,hr,hg⟩ := projective_restriction em hn hk hkn e he G H h hf
  have := (projective_overlap_iff em hn G ho).mp hg
  omega

end PHI1Paper.TreeOverlapTransitive
