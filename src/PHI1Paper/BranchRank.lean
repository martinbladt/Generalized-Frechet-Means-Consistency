module
public import PHI1Paper.BranchProjection

@[expose] public section

namespace PHI1Paper.BranchRestriction
open PhiMeans.ChoiceFree PHI1ACFree MaskAlgebra MaskPermutations ClusterHeights
open PHI1Choice.FiniteGram PHI1Equivariance.PermutationRepresentation PSDGram
open ProperTreeCoordinates ProperTreeSymmetry GeneralTreeGram TreeEquivariantExistence
open CanonicalAmbientAction FiniteOrthogonalCongruence NormalizedCompletion SharpGramFactor
open ProjectiveGramClassification TreeFreePairClosure
set_option autoImplicit false
local instance : IsOrderedRing CutReal := CutScalars.orderedRing
attribute [local instance 3000] branchGroup
local notation "C" => CutReal
variable {k n q : ℕ}


open TreeRayPoints ConeRankShift
variable (hn : 2 ≤ n) (ρ : P (n+1)) (v : Family (n+1) q)

theorem ray_ne_zero (w : Family n q) (h : NoCompatibleCollisions (gram w)) (i : Idx n) :
    w i ≠ 0 := by
  intro hi
  have e := h _ _ (unit_admissible i) (zero_admissible n)
    ((CutEuclideanGram.coordinate_collision_iff _ w (fun _ _ => rfl) _ _).mp (by
      rw [combine_unit,combine_zero,hi]))
  exact (unit_nonzero_iff i i).mpr rfl (congrFun e i)

theorem axis_ne_zero (hv : NoCompatibleCollisions (gram v)) :
    dot (axis hn ρ v) (axis hn ρ v) ≠ 0 := by
  intro h
  have hz := (CutEuclideanGram.dot_self_zero_iff _).mp h
  apply ray_ne_zero v hv ((fan hn ρ).r)
  funext l
  apply nat_left_cancel (denominator_positive (proper_up (hfull hn)))
  rw [Pi.zero_apply,mul_zero]
  exact congrFun hz l

theorem recover_rank (em : ∀ P : Prop, P ∨ ¬ P) (w : Family n q) (a : Coordinates q)
    (ha : dot a a ≠ 0) (hw : ∀ i, dot (w i) a=0) :
    ∃ d, q=d+1 ∧ ∃ u : Family n d, gram u=gram w := by
  have had : RankAtMost (adjoinScalar (dot a a) (gram w)) q := by
    apply ((factor_iff_positiveSemidefinite_rank_bound em _ (d:=q)).mp ?_).2
    refine ⟨Fin.cases a w,?_⟩
    intro i j
    refine Fin.cases ?_ (fun x => ?_) i
    · refine Fin.cases ?_ (fun y => ?_) j
      · rfl
      · exact (dot_comm a (w y)).trans (hw y)
    · refine Fin.cases ?_ (fun y => ?_) j
      · exact hw x
      · rfl
  cases q with
  | zero => exact (adjoin_not_rank_zero _ ha _ had).elim
  | succ d =>
    have hr := rankAtMost_of_adjoin_rankAtMost em _ ha _ had
    obtain ⟨u,hu⟩ := exists_factor_of_rank_bound em _ 
      (CutEuclideanGram.positiveSemidefinite_of_factor _ w (fun _ _ => rfl)) hr
    exact ⟨d,rfl,u,funext (fun i => funext (hu i))⟩

theorem proj_rank (em : ∀ P : Prop, P ∨ ¬ P) (hc : CompatibleEntries (gram v))
    (hv : NoCompatibleCollisions (gram v)) :
    ∃ d, q=d+1 ∧ ∃ u : Family n d, gram u=gram (proj hn ρ v) :=
  recover_rank em _ _ (axis_ne_zero hn ρ v hv) (proj_ortho hn ρ v hc)

theorem idx_action {σ : P n} {τ : P (n+1)}
    (hz : τ (ρ 0) = ρ 0) (hs : ∀ i : Fin n, τ (ρ i.succ)=ρ (σ i).succ)
    (A : Mask n) (ha : 2 ≤ card A) (ha' : 2 ≤ card (relabel σ A)) :
    idx ρ (relabel σ A) ha' = indexPermutation τ (idx ρ A ha) := by
  apply cluster_injective
  rw [cluster_idx,cluster_indexPermutation,cluster_idx]
  apply ext_bits
  intro j
  obtain ⟨x,rfl⟩ := τ.surjective j
  obtain ⟨y,rfl⟩ := ρ.surjective x
  rw [bit_relabel_apply τ,bit_relabel_apply ρ]
  refine Fin.cases ?_ (fun i => ?_) y
  · rw [hz,bit_relabel_apply]; rfl
  · rw [hs,bit_relabel_apply]
    exact bit_relabel_apply σ A i

theorem idx_action_cluster {σ : P n} {τ : P (n+1)}
    (hz : τ (ρ 0) = ρ 0) (hs : ∀ i : Fin n, τ (ρ i.succ)=ρ (σ i).succ) (i : Idx n) :
    idx ρ (cluster (indexPermutation σ i)) (cluster_proper (indexPermutation σ i)).1 =
      indexPermutation τ (idx ρ (cluster i) (cluster_proper i).1) := by
  exact (show _ = idx ρ (relabel σ (cluster i)) (by rw [card_relabel]; exact (cluster_proper i).1)
    from by apply cluster_injective; rw [cluster_idx,cluster_idx,cluster_indexPermutation]).trans
      (idx_action ρ hz hs _ _ _)

theorem proj_invariant (hc : CompatibleEntries (gram v)) {σ : P n} {τ : P (n+1)}
    (hz : τ (ρ 0) = ρ 0) (hs : ∀ i : Fin n, τ (ρ i.succ)=ρ (σ i).succ)
    (h : PSDPermutations.Invariant (gram v) (indexPermutation τ)) :
    PSDPermutations.Invariant (gram (proj hn ρ v)) (indexPermutation σ) := by
  intro i j
  rw [gram,gram,proj,proj,proj,proj,dot_smul_left,dot_smul_right,dot_smul_left,dot_smul_right,
    Y_dot hn ρ v hc,Y_dot hn ρ v hc,W_dot,W_dot,idx_action_cluster ρ hz hs,
    idx_action_cluster ρ hz hs,h]
  simp only [D,s,diagonalScale,denominator,card_up,cluster_indexPermutation,card_relabel]

end PHI1Paper.BranchRestriction
