module

public import PHI1Paper.SharpGramFactor
public import PHI1Paper.ProperTreeCoordinates

@[expose] public section

/-! # Arbitrary compatible Gram matrices on actual tree spaces

The input is any PSD proper-cluster matrix satisfying the compatible entries
and a finite algebraic rank bound. The output is a map on actual native
ultrametric distance matrices in the prescribed target dimension. The
finite hierarchy collision criterion implies global injectivity.
-/

namespace PHI1Paper.GeneralTreeGram
open PhiMeans.ChoiceFree PHI1ACFree
open MaskAlgebra ClusterHeights SourceCentering SourceMetric NormalizedCompletion
open PHI1Choice.FiniteGram PHI1ACFree.PSDGram

local instance : IsOrderedRing CutReal := CutScalars.orderedRing

theorem compatible_matrix_pairing_eq_target (em : ∀ P : Prop, P ∨ ¬ P)
    {n k d : ℕ} (hn : 2 ≤ n) (F : Fin k → Mask n) (hF : IsHierarchy F)
    (v : Mask n → Fin d → CutReal)
    (hv : ∀ A B, Proper A → Proper B → Compat A B →
      PHI1Choice.FiniteGram.dot (v A) (v B)=completion A B)
    (a b : Mask n → CutReal) (ha : SupportedIn F a) (hb : SupportedIn F b) :
    matDot (combineMatrices ray a) (combineMatrices ray b) =
      2*PHI1Choice.FiniteGram.dot (ClusterFactor.combineMasks v a) (ClusterFactor.combineMasks v b) := by
  rw [matDot_combineMatrices, ClusterFactor.dot_combineMasks]
  calc
    _ = sum (fun A => a A*sum (fun B => b B*
        (2*PHI1Choice.FiniteGram.dot (v A) (v B)))) := by
      apply congrArg sum
      funext A
      rcases em (a A=0) with ha0 | ha0
      · rw [ha0, zero_mul, zero_mul]
      · obtain ⟨i, hi⟩ := ha A ha0
        congr 1
        apply congrArg sum
        funext B
        rcases em (b B=0) with hb0 | hb0
        · rw [hb0, zero_mul, zero_mul]
        · obtain ⟨j, hj⟩ := hb B hb0
          have hA : Proper A := hi ▸ hF.1 i
          have hB : Proper B := hj ▸ hF.1 j
          have hAB : Compat A B := hi ▸ hj ▸ hF.2 i j
          rw [ray_gram_compatible hn hA hB hAB, hv A B hA hB hAB]
    _ = _ := by
      have he : (fun A => a A*sum (fun B => b B*(2*PHI1Choice.FiniteGram.dot (v A) (v B)))) =
          (fun A => 2*(a A*sum (fun B => b B*PHI1Choice.FiniteGram.dot (v A) (v B)))) := by
        funext A
        have hi : (fun B => b B*(2*PHI1Choice.FiniteGram.dot (v A) (v B))) =
            (fun B => 2*(b B*PHI1Choice.FiniteGram.dot (v A) (v B))) := by funext B; ring
        rw [hi, sum_mul_left]
        ring
      rw [he, sum_mul_left]

theorem compatible_same_cell_squared_distance (em : ∀ P : Prop, P ∨ ¬ P)
    {n k q : ℕ} (hn : 2 ≤ n) (F : Fin k → Mask n) (hF : IsHierarchy F)
    (v : Mask n → Fin q → CutReal)
    (hv : ∀ A B, Proper A → Proper B → Compat A B →
      PHI1Choice.FiniteGram.dot (v A) (v B)=completion A B)
    (d e : Matrix CutReal n)
    (hd : TreeClusterGeometry.IsUltrametric d) (he : TreeClusterGeometry.IsUltrametric e)
    (hcellD : LatticeSource.ThresholdSupported F d)
    (hcellE : LatticeSource.ThresholdSupported F e) (hm : mass d=mass e) :
    CutEuclidean.distanceData.dist (ClusterFactor.combineMasks v (beta d))
        (ClusterFactor.combineMasks v (beta e)) *
      CutEuclidean.distanceData.dist (ClusterFactor.combineMasks v (beta d))
        (ClusterFactor.combineMasks v (beta e)) = squaredDistance d e := by
  have hs := supported_sub em F (beta d) (beta e)
    (beta_supported em hn F hF d hd hcellD) (beta_supported em hn F hF e he hcellE)
  rw [CutEuclidean.distance_mul_self]
  change CutEuclidean.dot
      (ClusterFactor.combineMasks v (beta d)-ClusterFactor.combineMasks v (beta e))
      (ClusterFactor.combineMasks v (beta d)-ClusterFactor.combineMasks v (beta e)) = _
  rw [CutEuclideanGram.native_dot_eq_recursive, ← ClusterFactor.combineMasks_sub]
  unfold squaredDistance
  rw [matrix_difference_reconstruct em hn d e hd he hm,
    compatible_matrix_pairing_eq_target em hn F hF v hv _ _ hs hs,
    ← mul_assoc, inverse_two, one_mul]

/-- The constructed map preserves the actual Euclidean distance on every
common tree cell. This statement covers full cells, including their faces. -/
theorem compatible_same_cell_distance (em : ∀ P : Prop, P ∨ ¬ P)
    {n k q : ℕ} (hn : 2 ≤ n) (F : Fin k → Mask n) (hF : IsHierarchy F)
    (v : Mask n → Fin q → CutReal)
    (hv : ∀ A B, Proper A → Proper B → Compat A B →
      PHI1Choice.FiniteGram.dot (v A) (v B)=completion A B)
    (d e : Matrix CutReal n)
    (hd : TreeClusterGeometry.IsUltrametric d) (he : TreeClusterGeometry.IsUltrametric e)
    (hcellD : LatticeSource.ThresholdSupported F d)
    (hcellE : LatticeSource.ThresholdSupported F e) (hm : mass d=mass e) :
    CutEuclidean.distanceData.dist (ClusterFactor.combineMasks v (beta d))
      (ClusterFactor.combineMasks v (beta e)) = distance d e := by
  have hs := (compatible_same_cell_squared_distance em hn F hF v hv d e hd he hcellD hcellE hm).trans
    (distance_squared d e).symm
  exact le_antisymm
    (BracketedReal.le_of_cutMul_self_le_cutMul_self (distance_nonnegative d e) hs.le)
    (BracketedReal.le_of_cutMul_self_le_cutMul_self (CutEuclidean.distanceData.nonnegative _ _) hs.ge)

abbrev ProperMatrix (n : ℕ) :=
  Fin (ProperClusterIndex.size n) → Fin (ProperClusterIndex.size n) → CutReal

def CompatibleEntries {n : ℕ} (M : ProperMatrix n) : Prop :=
  ∀ i j, Compat (ProperTreeCoordinates.cluster i) (ProperTreeCoordinates.cluster j) →
    M i j=completion (ProperTreeCoordinates.cluster i) (ProperTreeCoordinates.cluster j)

/-- Pure finite coefficient nonintersection: each coefficient vector is
nonnegative with compatible support, possibly in a different hierarchy. -/
def NoCompatibleCollisions {n : ℕ} (M : ProperMatrix n) : Prop :=
  ∀ a b, ProperTreeCoordinates.Admissible a → ProperTreeCoordinates.Admissible b →
    form M (a-b) (a-b)=0 → a=b

def PreservesFullCells {n q : ℕ} (f : ProjectiveTree n → Fin q → CutReal) : Prop :=
  ∀ {k : ℕ} (F : Fin k → Mask n), IsHierarchy F →
    ∀ x y : ProjectiveTree n, LatticeSource.ThresholdSupported F x.val →
      LatticeSource.ThresholdSupported F y.val →
      CutEuclidean.distanceData.dist (f x) (f y)=distance x.val y.val

theorem extended_factor_compatible {n q : ℕ} (M : ProperMatrix n)
    (hM : CompatibleEntries M) (v : Fin (ProperClusterIndex.size n) → Fin q → CutReal)
    (hv : ∀ i j, gram v i j=M i j) :
    ∀ A B, Proper A → Proper B → Compat A B →
      dot (ProperTreeCoordinates.extendVectors v A) (ProperTreeCoordinates.extendVectors v B)=
        completion A B := by
  intro A B hA hB hAB
  rw [ProperTreeCoordinates.extendVectors,dif_pos hA,
    ProperTreeCoordinates.extendVectors,dif_pos hB]
  change gram v (ProperTreeCoordinates.clusterIndex A hA)
    (ProperTreeCoordinates.clusterIndex B hB)=completion A B
  rw [hv]
  have hcompat : Compat
      (ProperTreeCoordinates.cluster (ProperTreeCoordinates.clusterIndex A hA))
      (ProperTreeCoordinates.cluster (ProperTreeCoordinates.clusterIndex B hB)) := by
    rw [ProperTreeCoordinates.cluster_clusterIndex,ProperTreeCoordinates.cluster_clusterIndex]
    exact hAB
  rw [hM _ _ hcompat,ProperTreeCoordinates.cluster_clusterIndex,
    ProperTreeCoordinates.cluster_clusterIndex]

/-- A factor with only the required compatible entries already preserves
the actual source metric on every complete hierarchy cell. -/
theorem constructed_map_preserves_full_cells (em : ∀ P : Prop, P ∨ ¬P)
    {n q : ℕ} (hn : 2 ≤ n) (M : ProperMatrix n) (hM : CompatibleEntries M)
    (v : Fin (ProperClusterIndex.size n) → Fin q → CutReal)
    (hv : ∀ i j, gram v i j=M i j) :
    PreservesFullCells (ProperTreeCoordinates.map v) := by
  intro k F hF x y hx hy
  rw [ProperTreeCoordinates.map_eq_maskMap em hn v x,
    ProperTreeCoordinates.map_eq_maskMap em hn v y]
  have hm : mass x.val=mass y.val :=
    ((mass_eq_one_iff_projectiveSlice x.val).mpr x.property.2).trans
      ((mass_eq_one_iff_projectiveSlice y.val).mpr y.property.2).symm
  exact compatible_same_cell_distance em hn F hF _
    (extended_factor_compatible M hM v hv) x.val y.val x.property.1 y.property.1 hx hy hm

/-- Exact injectivity test on the canonical coordinates of actual projective
ultrametrics; the finite cone criterion below is a sufficient certificate. -/
theorem constructed_map_injective_iff (em : ∀ P : Prop, P ∨ ¬P)
    {n q : ℕ} (hn : 2 ≤ n) (M : ProperMatrix n)
    (v : Fin (ProperClusterIndex.size n) → Fin q → CutReal)
    (hv : ∀ i j, gram v i j=M i j) :
    Function.Injective (ProperTreeCoordinates.map v) ↔
      ∀ x y : ProjectiveTree n,
        form M (ProperTreeCoordinates.coordinates x.val-ProperTreeCoordinates.coordinates y.val)
          (ProperTreeCoordinates.coordinates x.val-ProperTreeCoordinates.coordinates y.val)=0 →
        ProperTreeCoordinates.coordinates x.val=ProperTreeCoordinates.coordinates y.val := by
  constructor
  · intro hi x y h
    have he : ProperTreeCoordinates.map v x=ProperTreeCoordinates.map v y :=
      (CutEuclideanGram.coordinate_collision_iff M v hv _ _).mpr h
    exact congrArg (fun z : ProjectiveTree n => ProperTreeCoordinates.coordinates z.val) (hi he)
  · intro h x y he
    apply ProperTreeCoordinates.coordinates_injective em hn
    exact h x y ((CutEuclideanGram.coordinate_collision_iff M v hv _ _).mp he)

theorem constructed_map_injective_of_no_collisions (em : ∀ P : Prop, P ∨ ¬P)
    {n q : ℕ} (hn : 2 ≤ n) (M : ProperMatrix n) (hM : NoCompatibleCollisions M)
    (v : Fin (ProperClusterIndex.size n) → Fin q → CutReal)
    (hv : ∀ i j, gram v i j=M i j) :
    Function.Injective (ProperTreeCoordinates.map v) := by
  apply (constructed_map_injective_iff em hn M v hv).mpr
  intro x y he
  exact hM _ _ (ProperTreeCoordinates.coordinates_admissible em hn x.val x.property.1)
    (ProperTreeCoordinates.coordinates_admissible em hn y.val y.property.1) he

/-- Arbitrary compatible PSD data, with an algebraic rank bound, give an
actual tree map in every prescribed admissible target dimension. -/
theorem exists_cellwise_map_in_dimension (em : ∀ P : Prop, P ∨ ¬P)
    {n q : ℕ} (hn : 2 ≤ n) (M : ProperMatrix n)
    (hPSD : PositiveSemidefinite M) (hRank : SharpGramFactor.RankAtMost M q)
    (hEntries : CompatibleEntries M) :
    ∃ v : Fin (ProperClusterIndex.size n) → Fin q → CutReal,
      (∀ i j, gram v i j=M i j) ∧ PreservesFullCells (ProperTreeCoordinates.map v) := by
  obtain ⟨v,hv⟩ := SharpGramFactor.exists_factor_of_rank_bound em M hPSD hRank
  exact ⟨v,hv,constructed_map_preserves_full_cells em hn M hEntries v hv⟩

/-- This theorem concerns actual source matrices, not a supplied abstract
coefficient fan. The no-collision certificate gives global injectivity. -/
theorem exists_injective_cellwise_map_in_dimension (em : ∀ P : Prop, P ∨ ¬P)
    {n q : ℕ} (hn : 2 ≤ n) (M : ProperMatrix n)
    (hPSD : PositiveSemidefinite M) (hRank : SharpGramFactor.RankAtMost M q)
    (hEntries : CompatibleEntries M) (hCollision : NoCompatibleCollisions M) :
    ∃ v : Fin (ProperClusterIndex.size n) → Fin q → CutReal,
      (∀ i j, gram v i j=M i j) ∧ Function.Injective (ProperTreeCoordinates.map v) ∧
      PreservesFullCells (ProperTreeCoordinates.map v) := by
  obtain ⟨v,hv⟩ := SharpGramFactor.exists_factor_of_rank_bound em M hPSD hRank
  exact ⟨v,hv,constructed_map_injective_of_no_collisions em hn M hCollision v hv,
    constructed_map_preserves_full_cells em hn M hEntries v hv⟩

end PHI1Paper.GeneralTreeGram

