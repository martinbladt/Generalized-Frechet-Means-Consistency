module

public import PHI1ACFree.SourceMetric

@[expose] public section

/-! # The actual unprojectivized cone, with its equidistant coordinate

The extra coordinate is `mass(d) / sqrt(N)`. Its square is the Euclidean
contribution of the equidistant component. The source metric is the literal
square root of one half of the ordered matrix squared distance.
-/

namespace PHI1ACFree.SourceConeMetric

open PhiMeans.ChoiceFree MaskAlgebra ClusterHeights SourceCentering SourceMetric
open NativeClusterCoefficients NormalizedCompletion

local instance : IsOrderedRing CutReal := CutScalars.orderedRing

theorem matDot_add_left {n : ℕ} (x y z : Matrix CutReal n) :
    matDot (fun i j => x i j+y i j) z=matDot x z+matDot y z := by
  simp only [matDot, add_mul, matSum_add]

theorem matDot_add_right {n : ℕ} (x y z : Matrix CutReal n) :
    matDot x (fun i j => y i j+z i j)=matDot x y+matDot x z := by
  simp only [matDot, mul_add, matSum_add]

theorem ray_diagonal {n : ℕ} (A : Mask n) (i : Fin n) : ray A i i=0 := by
  rw [ray, equi_diagonal, inside_diagonal, sub_self, mul_zero]

theorem matSum_ray {n : ℕ} (hn : 2 ≤ n) (A : Mask n) : matSum (ray A)=0 := by
  have hi : (n.choose 2 : CutReal)*natInverse (n.choose 2)=1 := natInverse_cancel (Nat.choose_pos hn)
  unfold ray
  rw [matSum_mul, matSum_sub, matSum_equi, matSum_inside]
  calc
    _ = natInverse (denominator A) *
        (2*((card A).choose 2 : CutReal)*((n.choose 2 : CutReal)*natInverse (n.choose 2)-1)) := by ring
    _ = _ := by rw [hi, sub_self, mul_zero, mul_zero]

theorem combineMatrices_ray_diagonal {n : ℕ} (a : Mask n → CutReal) (i : Fin n) :
    combineMatrices ray a i i=0 := by
  simp only [combineMatrices, ray_diagonal, mul_zero, sum_zero]

theorem matSum_combineMatrices_ray {n : ℕ} (hn : 2 ≤ n) (a : Mask n → CutReal) :
    matSum (combineMatrices ray a)=0 := by
  unfold combineMatrices
  rw [matSum_mask_sum]
  simp only [matSum_mul, matSum_ray hn, mul_zero, sum_zero]

theorem matrix_difference_decomposition (em : ∀ P : Prop, P ∨ ¬ P)
    {n : ℕ} (hn : 2 ≤ n) (d e : Matrix CutReal n)
    (hd : TreeClusterGeometry.IsUltrametric d) (he : TreeClusterGeometry.IsUltrametric e) :
    (fun i j => d i j-e i j) = fun i j =>
      combineMatrices ray (fun A => beta d A-beta e A) i j +
        equi (natInverse (n.choose 2)*(mass d-mass e)) i j := by
  rw [combineMatrices_sub]
  funext i j
  have hd' := congrArg (fun z : Matrix CutReal n => z i j) (center_reconstruct em hn d hd)
  have he' := congrArg (fun z : Matrix CutReal n => z i j) (center_reconstruct em hn e he)
  change center d i j = combineMatrices ray (beta d) i j at hd'
  change center e i j = combineMatrices ray (beta e) i j at he'
  change d i j-e i j = (combineMatrices ray (beta d) i j-combineMatrices ray (beta e) i j) + _
  rw [← hd', ← he']
  unfold center equi mean
  by_cases hij : i=j
  · simp only [if_pos hij]; ring
  · simp only [if_neg hij]; ring

theorem matrix_norm_decomposition (em : ∀ P : Prop, P ∨ ¬ P)
    {n : ℕ} (hn : 2 ≤ n) (d e : Matrix CutReal n)
    (hd : TreeClusterGeometry.IsUltrametric d) (he : TreeClusterGeometry.IsUltrametric e) :
    matDot (fun i j => d i j-e i j) (fun i j => d i j-e i j) =
      matDot (combineMatrices ray (fun A => beta d A-beta e A))
        (combineMatrices ray (fun A => beta d A-beta e A)) +
      2*(n.choose 2 : CutReal)*(natInverse (n.choose 2)*(mass d-mass e))*
        (natInverse (n.choose 2)*(mass d-mass e)) := by
  rw [matrix_difference_decomposition em hn d e hd he,
    matDot_add_left, matDot_add_right, matDot_add_right,
    matDot_equi_right _ _ (combineMatrices_ray_diagonal _),
    matDot_equi_left _ _ (combineMatrices_ray_diagonal _),
    matSum_combineMatrices_ray hn, mul_zero, add_zero, zero_add,
    matDot_equi_left _ _ (equi_diagonal _), matSum_equi]
  ring

theorem squaredDistance_decomposition (em : ∀ P : Prop, P ∨ ¬ P)
    {n : ℕ} (hn : 2 ≤ n) (d e : Matrix CutReal n)
    (hd : TreeClusterGeometry.IsUltrametric d) (he : TreeClusterGeometry.IsUltrametric e) :
    squaredDistance d e =
      natInverse 2 * matDot (combineMatrices ray (fun A => beta d A-beta e A))
        (combineMatrices ray (fun A => beta d A-beta e A)) +
      natInverse (n.choose 2)*(mass d-mass e)*(mass d-mass e) := by
  have hi : (n.choose 2 : CutReal)*natInverse (n.choose 2)=1 := natInverse_cancel (Nat.choose_pos hn)
  unfold squaredDistance
  rw [matrix_norm_decomposition em hn d e hd he]
  calc
    _ = natInverse 2 * matDot (combineMatrices ray (fun A => beta d A-beta e A))
          (combineMatrices ray (fun A => beta d A-beta e A)) +
        (natInverse 2*2)*((n.choose 2 : CutReal)*natInverse (n.choose 2))*
          natInverse (n.choose 2)*(mass d-mass e)*(mass d-mass e) := by ring
    _ = _ := by rw [inverse_two, hi, one_mul, one_mul]

def radialScale {n : ℕ} (hn : 2 ≤ n) : CutReal :=
  BracketedReal.cutSqrt (natInverse (n.choose 2))
    (natInverse_positive (Nat.choose_pos hn)).le

theorem radialScale_squared {n : ℕ} (hn : 2 ≤ n) :
    radialScale hn*radialScale hn=natInverse (n.choose 2) := BracketedReal.cutSqrt_mul_self _

theorem radialScale_cancel {n : ℕ} (hn : 2 ≤ n) {x y : CutReal}
    (h : radialScale hn*x=radialScale hn*y) : x=y := by
  have hi : (n.choose 2 : CutReal)*(radialScale hn*radialScale hn)=1 := by
    rw [radialScale_squared, natInverse_cancel (Nat.choose_pos hn)]
  have he (z : CutReal) : (n.choose 2 : CutReal)*radialScale hn*(radialScale hn*z)=z := by
    calc
      _ = ((n.choose 2 : CutReal)*(radialScale hn*radialScale hn))*z := by ring
      _ = _ := by rw [hi, one_mul]
  have hh := congrArg (fun z => (n.choose 2 : CutReal)*radialScale hn*z) h
  rwa [he x, he y] at hh

abbrev ConeTree (n : ℕ) := {d : Matrix CutReal n // TreeClusterGeometry.IsUltrametric d}

def coneCoordinates {n q : ℕ} (hn : 2 ≤ n) (v : Mask n → Fin q → CutReal)
    (d : Matrix CutReal n) : Fin (q+1) → CutReal :=
  Fin.cases (radialScale hn*mass d) (ClusterFactor.combineMasks v (beta d))

def coneMap {n q : ℕ} (hn : 2 ≤ n) (v : Mask n → Fin q → CutReal) :
    ConeTree n → Fin (q+1) → CutReal := fun x => coneCoordinates hn v x.val

theorem coneMap_injective (em : ∀ P : Prop, P ∨ ¬ P)
    {n q : ℕ} (hn : 2 ≤ n) (v : Mask n → Fin q → CutReal)
    (hv : ∀ A B, PHI1Choice.FiniteGram.dot (v A) (v B)=completion A B) :
    Function.Injective (coneMap hn v) := by
  intro x y h
  have h0 := congrFun h 0
  change radialScale hn*mass x.val=radialScale hn*mass y.val at h0
  have hm := radialScale_cancel hn h0
  have hs : ClusterFactor.combineMasks v (beta x.val)=ClusterFactor.combineMasks v (beta y.val) := by
    funext i
    exact congrFun h i.succ
  have hb := ClusterFactor.combineMasks_injective_on_proper em hn v hv _ _
    (beta_proper_support em hn x.val x.property) (beta_proper_support em hn y.val y.property) hs
  exact Subtype.ext (equal_from_mass_and_beta em hn x.property y.property hm hb)

theorem same_cell_cone_squared_distance (em : ∀ P : Prop, P ∨ ¬ P)
    {n k q : ℕ} (hn : 2 ≤ n) (F : Fin k → Mask n) (hF : IsHierarchy F)
    (v : Mask n → Fin q → CutReal)
    (hv : ∀ A B, PHI1Choice.FiniteGram.dot (v A) (v B)=completion A B)
    (d e : Matrix CutReal n)
    (hd : TreeClusterGeometry.IsUltrametric d) (he : TreeClusterGeometry.IsUltrametric e)
    (hcellD : LatticeSource.ThresholdSupported F d)
    (hcellE : LatticeSource.ThresholdSupported F e) :
    CutEuclidean.distanceData.dist (coneCoordinates hn v d) (coneCoordinates hn v e) *
      CutEuclidean.distanceData.dist (coneCoordinates hn v d) (coneCoordinates hn v e) =
        squaredDistance d e := by
  have hs := supported_sub em F (beta d) (beta e)
    (beta_supported em hn F hF d hd hcellD) (beta_supported em hn F hF e he hcellE)
  rw [CutEuclidean.distance_mul_self]
  change CutEuclidean.dot (coneCoordinates hn v d-coneCoordinates hn v e)
    (coneCoordinates hn v d-coneCoordinates hn v e) = _
  rw [CutEuclideanGram.native_dot_eq_recursive]
  change (radialScale hn*mass d-radialScale hn*mass e)*
      (radialScale hn*mass d-radialScale hn*mass e) +
    PHI1Choice.FiniteGram.dot
      (ClusterFactor.combineMasks v (beta d)-ClusterFactor.combineMasks v (beta e))
      (ClusterFactor.combineMasks v (beta d)-ClusterFactor.combineMasks v (beta e)) = _
  rw [← ClusterFactor.combineMasks_sub, squaredDistance_decomposition em hn d e hd he,
    matrix_pairing_eq_target em hn F hF v hv _ _ hs hs, ← mul_assoc, inverse_two, one_mul]
  have hr : (radialScale hn*mass d-radialScale hn*mass e)*
      (radialScale hn*mass d-radialScale hn*mass e) =
      natInverse (n.choose 2)*(mass d-mass e)*(mass d-mass e) := by
    calc
      _ = (radialScale hn*radialScale hn)*(mass d-mass e)*(mass d-mass e) := by ring
      _ = _ := by rw [radialScale_squared]
  rw [hr, add_comm]

theorem same_cell_cone_distance (em : ∀ P : Prop, P ∨ ¬ P)
    {n k q : ℕ} (hn : 2 ≤ n) (F : Fin k → Mask n) (hF : IsHierarchy F)
    (v : Mask n → Fin q → CutReal)
    (hv : ∀ A B, PHI1Choice.FiniteGram.dot (v A) (v B)=completion A B)
    (d e : Matrix CutReal n)
    (hd : TreeClusterGeometry.IsUltrametric d) (he : TreeClusterGeometry.IsUltrametric e)
    (hcellD : LatticeSource.ThresholdSupported F d)
    (hcellE : LatticeSource.ThresholdSupported F e) :
    CutEuclidean.distanceData.dist (coneCoordinates hn v d) (coneCoordinates hn v e) =
      distance d e := by
  have hs := (same_cell_cone_squared_distance em hn F hF v hv d e hd he hcellD hcellE).trans
    (distance_squared d e).symm
  exact le_antisymm
    (BracketedReal.le_of_cutMul_self_le_cutMul_self (distance_nonnegative d e) hs.le)
    (BracketedReal.le_of_cutMul_self_le_cutMul_self (CutEuclidean.distanceData.nonnegative _ _) hs.ge)

/-- Actual all-leaf cone embedding, injective and isometric on every full
hierarchy cell, with one coordinate beyond the proper-cluster bound. -/
theorem exists_injective_cellwise_cone_map (em : ∀ P : Prop, P ∨ ¬ P)
    {n : ℕ} (hn : 2 ≤ n) :
    ∃ v : Mask n → Fin (2^n-n-2) → CutReal,
      (∀ A B, PHI1Choice.FiniteGram.dot (v A) (v B)=completion A B) ∧
      Function.Injective (coneMap hn v) ∧
      ∀ {k : ℕ} (F : Fin k → Mask n), IsHierarchy F →
        ∀ x y : ConeTree n, LatticeSource.ThresholdSupported F x.val →
          LatticeSource.ThresholdSupported F y.val →
          CutEuclidean.distanceData.dist (coneMap hn v x) (coneMap hn v y) =
            distance x.val y.val := by
  obtain ⟨v, hv, _⟩ := CompressedClusterFactor.exists_injective_proper_coefficient_map em hn
  refine ⟨v, hv, coneMap_injective em hn v hv, ?_⟩
  intro k F hF x y hx hy
  exact same_cell_cone_distance em hn F hF v hv x.val y.val x.property y.property hx hy

end PHI1ACFree.SourceConeMetric
