module

public import PHI1Paper.GeneralTreeGram
public import PHI1Paper.ProjectiveCoefficientRealization

@[expose] public section

/-! # Exact finite collision criterion for actual projective trees

The nonintersection condition on the finite hierarchy cones is necessary
and sufficient for injectivity of the actual canonical-coordinate map.
Necessity uses a common positive contraction into the realized unit simplices.
-/

namespace PHI1Paper.TreeGramCollisionCriterion

open PhiMeans.ChoiceFree PHI1ACFree
open MaskAlgebra ClusterHeights SourceCentering
open PHI1Choice.FiniteGram PHI1ACFree.PSDGram
open ProperTreeCoordinates GeneralTreeGram ProjectiveCoefficientRealization

local instance : IsOrderedRing CutReal := CutScalars.orderedRing

theorem admissible_scale {n : ℕ} (a : Fin (ProperClusterIndex.size n) → CutReal)
    (ha : Admissible a) (c : CutReal) (hc : 0 ≤ c) : Admissible (fun i => c*a i) := by
  refine ⟨fun i => mul_nonneg hc (ha.1 i),?_⟩
  intro i j hi hj
  exact ha.2 i j
    (fun h => hi (by change c*a i=0; rw [h,mul_zero]))
    (fun h => hj (by change c*a j=0; rw [h,mul_zero]))

/-- A single nonnegative invertible scalar contracts both given vectors into
the unit coefficient simplices. The inverse is used only as a finite witness. -/
theorem exists_common_contraction (em : ∀ P : Prop, P ∨ ¬P)
    {n : ℕ} (a b : Fin (ProperClusterIndex.size n) → CutReal)
    (ha : Admissible a) (hb : Admissible b) :
    ∃ c L : CutReal, 0 ≤ c ∧ c*L=1 ∧
      finSum (fun i => c*a i) ≤ 1 ∧ finSum (fun i => c*b i) ≤ 1 := by
  let L : CutReal := 1+finSum a+finSum b
  have hsa := finSum_nonnegative a ha.1
  have hsb := finSum_nonnegative b hb.1
  have hL : 0 < L :=
    add_pos_of_pos_of_nonneg (add_pos_of_pos_of_nonneg CutAtomCompletion.one_positive hsa) hsb
  obtain ⟨c,hc⟩ := SharpGramFactor.cut_inverse_witness em L hL.ne'
  have hcpos : 0 ≤ c := by
    rcases NativeClusterCoefficients.total em 0 c with hh | hh
    · exact hh
    · have hmul := mul_le_mul_of_nonneg_right hh hL.le
      rw [hc,zero_mul] at hmul
      exact False.elim ((not_le_of_gt CutAtomCompletion.one_positive) hmul)
  have haL : finSum a ≤ L := by
    calc
      finSum a = 0+finSum a+0 := by ring
      _ ≤ 1+finSum a+finSum b :=
        add_le_add (add_le_add CutAtomCompletion.one_positive.le le_rfl) hsb
  have hbL : finSum b ≤ L := by
    calc
      finSum b = 0+0+finSum b := by ring
      _ ≤ 1+finSum a+finSum b :=
        add_le_add (add_le_add CutAtomCompletion.one_positive.le hsa) le_rfl
  refine ⟨c,L,hcpos,hc,?_,?_⟩
  · rw [finSum_mul_left]
    exact (mul_le_mul_of_nonneg_left haL hcpos).trans hc.le
  · rw [finSum_mul_left]
    exact (mul_le_mul_of_nonneg_left hbL hcpos).trans hc.le

theorem combine_scaled_coefficients {m q : ℕ}
    (v : Fin m → Fin q → CutReal) (a : Fin m → CutReal) (c : CutReal) :
    combine v (fun i => c*a i)=fun j => c*combine v a j := by
  funext j
  rw [combine_apply,dot_scale_left,combine_apply]

/-- A global collision of compatible coefficient cones scales to a collision
of actual projective ultrametrics. Thus the finite cone test is exact. -/
theorem constructed_map_injective_iff_no_compatible_collisions
    (em : ∀ P : Prop, P ∨ ¬P) {n q : ℕ} (hn : 2 ≤ n)
    (M : ProperMatrix n) (v : Fin (ProperClusterIndex.size n) → Fin q → CutReal)
    (hv : ∀ i j, gram v i j=M i j) :
    Function.Injective (ProperTreeCoordinates.map v) ↔ NoCompatibleCollisions M := by
  constructor
  · intro hinj a b ha hb hzero
    obtain ⟨c,L,hc,hcL,hca,hcb⟩ := exists_common_contraction em a b ha hb
    obtain ⟨x,hx⟩ := exists_projectiveTree_of_small_coefficients em hn
      (fun i => c*a i) (admissible_scale a ha c hc) hca
    obtain ⟨y,hy⟩ := exists_projectiveTree_of_small_coefficients em hn
      (fun i => c*b i) (admissible_scale b hb c hc) hcb
    have he : combine v a=combine v b :=
      (CutEuclideanGram.coordinate_collision_iff M v hv a b).mpr hzero
    have hxy : ProperTreeCoordinates.map v x=ProperTreeCoordinates.map v y := by
      change combine v (coordinates x.val)=combine v (coordinates y.val)
      rw [hx,hy,combine_scaled_coefficients,combine_scaled_coefficients,he]
    have hs : (fun i => c*a i)=(fun i => c*b i) :=
      hx.symm.trans ((congrArg (fun z : ProjectiveTree n => coordinates z.val) (hinj hxy)).trans hy)
    funext i
    have h := congrArg (fun z : CutReal => L*z) (congrFun hs i)
    have hLc : L*c=1 := (mul_comm L c).trans hcL
    simpa only [← mul_assoc,hLc,one_mul] using h
  · intro hM
    exact constructed_map_injective_of_no_collisions em hn M hM v hv

/-- At every target dimension, a compatible finite matrix admits an actual
injective full-cell realization exactly when it is PSD, has the required
algebraic rank bound, and has no collision between compatible cones. -/
theorem factor_embedding_iff_finite_gram_conditions
    (em : ∀ P : Prop, P ∨ ¬P) {n q : ℕ} (hn : 2 ≤ n)
    (M : ProperMatrix n) (hEntries : CompatibleEntries M) :
    (∃ v : Fin (ProperClusterIndex.size n) → Fin q → CutReal,
      (∀ i j, gram v i j=M i j) ∧ Function.Injective (ProperTreeCoordinates.map v) ∧
        PreservesFullCells (ProperTreeCoordinates.map v)) ↔
      PositiveSemidefinite M ∧ SharpGramFactor.RankAtMost M q ∧ NoCompatibleCollisions M := by
  constructor
  · rintro ⟨v,hv,hinj,_⟩
    have hfactor := (SharpGramFactor.factor_iff_positiveSemidefinite_rank_bound em M).mp ⟨v,hv⟩
    exact ⟨hfactor.1,hfactor.2,
      (constructed_map_injective_iff_no_compatible_collisions em hn M v hv).mp hinj⟩
  · rintro ⟨hPSD,hRank,hCollision⟩
    exact exists_injective_cellwise_map_in_dimension em hn M hPSD hRank hEntries hCollision

end PHI1Paper.TreeGramCollisionCriterion
