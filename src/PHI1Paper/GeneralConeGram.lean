module

public import PHI1Paper.ProjectiveGramClassification

@[expose] public section

/-! # Lifting every actual projective realization to the full tree cone

The compatible Gram equations alone suffice for the orthogonal height lift.
Its injectivity is exactly the same finite collision condition as on the
projective slice. Applying reconstruction lifts every arbitrary full-cell
projective isometry, without an affinity assumption or a normalization
selection function on nonzero cone points.
-/

namespace PHI1Paper.GeneralConeGram

open PhiMeans.ChoiceFree PHI1ACFree
open MaskAlgebra ClusterHeights SourceCentering SourceMetric NormalizedCompletion
open SourceConeMetric
open PHI1Choice.FiniteGram PHI1ACFree.PSDGram
open ProperTreeCoordinates GeneralTreeGram TreeRayPoints TreeGramCollisionCriterion

local instance : IsOrderedRing CutReal := CutScalars.orderedRing

def coneCoordinates {n q : ℕ} (hn : 2 ≤ n)
    (v : Fin (ProperClusterIndex.size n) → Fin q → CutReal)
    (d : SourceCentering.Matrix CutReal n) : Fin (q+1) → CutReal :=
  Fin.cases (radialScale hn*mass d) (combine v (coordinates d))

def coneMap {n q : ℕ} (hn : 2 ≤ n)
    (v : Fin (ProperClusterIndex.size n) → Fin q → CutReal) :
    ConeTree n → Fin (q+1) → CutReal := fun x => coneCoordinates hn v x.val

def PreservesFullConeCells {n q : ℕ} (f : ConeTree n → Fin q → CutReal) : Prop :=
  ∀ {k : ℕ} (F : Fin k → Mask n), IsHierarchy F →
    ∀ x y : ConeTree n, LatticeSource.ThresholdSupported F x.val →
      LatticeSource.ThresholdSupported F y.val →
      CutEuclidean.distanceData.dist (f x) (f y)=SourceMetric.distance x.val y.val

theorem coneCoordinates_eq_masks (em : ∀ P : Prop, P ∨ ¬P)
    {n q : ℕ} (hn : 2 ≤ n) (v : Fin (ProperClusterIndex.size n) → Fin q → CutReal)
    (d : SourceCentering.Matrix CutReal n) (hd : TreeClusterGeometry.IsUltrametric d) :
    coneCoordinates hn v d=SourceConeMetric.coneCoordinates hn (extendVectors v) d := by
  have hc := combine_proper v (beta d) (beta_proper_support em hn d hd)
  change (Fin.cases (radialScale hn*mass d) (combine v (coordinates d)) : Fin (q+1) → CutReal)=
    (Fin.cases (radialScale hn*mass d) (ClusterFactor.combineMasks (extendVectors v) (beta d)) : Fin (q+1) → CutReal)
  rw [show combine v (coordinates d)=ClusterFactor.combineMasks (extendVectors v) (beta d) from hc]

theorem compatible_cone_squared_distance (em : ∀ P : Prop, P ∨ ¬P)
    {n k q : ℕ} (hn : 2 ≤ n) (F : Fin k → Mask n) (hF : IsHierarchy F)
    (v : Mask n → Fin q → CutReal)
    (hv : ∀ A B, Proper A → Proper B → Compat A B → dot (v A) (v B)=completion A B)
    (d e : SourceCentering.Matrix CutReal n)
    (hd : TreeClusterGeometry.IsUltrametric d) (he : TreeClusterGeometry.IsUltrametric e)
    (hcellD : LatticeSource.ThresholdSupported F d)
    (hcellE : LatticeSource.ThresholdSupported F e) :
    CutEuclidean.distanceData.dist (SourceConeMetric.coneCoordinates hn v d)
        (SourceConeMetric.coneCoordinates hn v e) *
      CutEuclidean.distanceData.dist (SourceConeMetric.coneCoordinates hn v d)
        (SourceConeMetric.coneCoordinates hn v e)=squaredDistance d e := by
  have hs := supported_sub em F (beta d) (beta e)
    (beta_supported em hn F hF d hd hcellD) (beta_supported em hn F hF e he hcellE)
  rw [CutEuclidean.distance_mul_self]
  change CutEuclidean.dot (SourceConeMetric.coneCoordinates hn v d-SourceConeMetric.coneCoordinates hn v e)
    (SourceConeMetric.coneCoordinates hn v d-SourceConeMetric.coneCoordinates hn v e)=_
  rw [CutEuclideanGram.native_dot_eq_recursive]
  change (radialScale hn*mass d-radialScale hn*mass e)*
      (radialScale hn*mass d-radialScale hn*mass e) +
    dot (ClusterFactor.combineMasks v (beta d)-ClusterFactor.combineMasks v (beta e))
      (ClusterFactor.combineMasks v (beta d)-ClusterFactor.combineMasks v (beta e))=_
  rw [← ClusterFactor.combineMasks_sub,squaredDistance_decomposition em hn d e hd he,
    compatible_matrix_pairing_eq_target em hn F hF v hv _ _ hs hs,
    ← mul_assoc,inverse_two,one_mul]
  have hr : (radialScale hn*mass d-radialScale hn*mass e)*
      (radialScale hn*mass d-radialScale hn*mass e)=
      natInverse (n.choose 2)*(mass d-mass e)*(mass d-mass e) := by
    calc
      _ = (radialScale hn*radialScale hn)*(mass d-mass e)*(mass d-mass e) := by ring
      _ = _ := by rw [radialScale_squared]
  rw [hr,add_comm]

theorem coneMap_preserves_full_cells (em : ∀ P : Prop, P ∨ ¬P)
    {n q : ℕ} (hn : 2 ≤ n) (M : ProperMatrix n) (hEntries : CompatibleEntries M)
    (v : Fin (ProperClusterIndex.size n) → Fin q → CutReal)
    (hv : ∀ i j, gram v i j=M i j) : PreservesFullConeCells (coneMap hn v) := by
  intro k F hF x y hx hy
  have hs := compatible_cone_squared_distance em hn F hF (extendVectors v)
    (extended_factor_compatible M hEntries v hv) x.val y.val x.property y.property hx hy
  rw [← coneCoordinates_eq_masks em hn v x.val x.property,
    ← coneCoordinates_eq_masks em hn v y.val y.property] at hs
  have hh := hs.trans (distance_squared x.val y.val).symm
  exact le_antisymm
    (BracketedReal.le_of_cutMul_self_le_cutMul_self (distance_nonnegative x.val y.val) hh.le)
    (BracketedReal.le_of_cutMul_self_le_cutMul_self (CutEuclidean.distanceData.nonnegative _ _) hh.ge)

theorem matrix_equal_from_mass_coordinates (em : ∀ P : Prop, P ∨ ¬P)
    {n : ℕ} (hn : 2 ≤ n) (d e : SourceCentering.Matrix CutReal n)
    (hd : TreeClusterGeometry.IsUltrametric d) (he : TreeClusterGeometry.IsUltrametric e)
    (hm : mass d=mass e) (hc : coordinates d=coordinates e) : d=e := by
  apply equal_from_mass_and_beta em hn hd he hm
  funext A
  by_cases hA : Proper A
  · have hh := congrFun hc (clusterIndex A hA)
    change beta d (cluster (clusterIndex A hA))=beta e (cluster (clusterIndex A hA)) at hh
    rwa [cluster_clusterIndex] at hh
  · rw [beta_proper_support em hn d hd A hA,beta_proper_support em hn e he A hA]

def includeProjective {n : ℕ} (x : ProjectiveTree n) : ConeTree n := ⟨x.val,x.property.1⟩

theorem coneMap_on_projective {n q : ℕ} (hn : 2 ≤ n)
    (v : Fin (ProperClusterIndex.size n) → Fin q → CutReal) (x : ProjectiveTree n) :
    coneMap hn v (includeProjective x)=Fin.cases (radialScale hn) (ProperTreeCoordinates.map v x) := by
  change (Fin.cases (radialScale hn*mass x.val) (ProperTreeCoordinates.map v x) : Fin (q+1) → CutReal)=_
  rw [(mass_eq_one_iff_projectiveSlice x.val).mpr x.property.2,mul_one]

theorem coneMap_injective_iff_no_collisions (em : ∀ P : Prop, P ∨ ¬P)
    {n q : ℕ} (hn : 2 ≤ n) (M : ProperMatrix n)
    (v : Fin (ProperClusterIndex.size n) → Fin q → CutReal)
    (hv : ∀ i j, gram v i j=M i j) :
    Function.Injective (coneMap hn v) ↔ NoCompatibleCollisions M := by
  constructor
  · intro hinj
    apply (constructed_map_injective_iff_no_compatible_collisions em hn M v hv).mp
    intro x y he
    have hh : coneMap hn v (includeProjective x)=coneMap hn v (includeProjective y) := by
      rw [coneMap_on_projective,coneMap_on_projective,he]
    exact Subtype.ext (congrArg (fun z : ConeTree n => z.val) (hinj hh))
  · intro hM x y he
    have h0 := congrFun he 0
    change radialScale hn*mass x.val=radialScale hn*mass y.val at h0
    have hm := radialScale_cancel hn h0
    have ht : combine v (coordinates x.val)=combine v (coordinates y.val) := by
      funext i
      exact congrFun he i.succ
    have hz := (CutEuclideanGram.coordinate_collision_iff M v hv _ _).mp ht
    have hc := hM _ _ (coordinates_admissible em hn x.val x.property)
      (coordinates_admissible em hn y.val y.property) hz
    exact Subtype.ext (matrix_equal_from_mass_coordinates em hn x.val y.val x.property y.property hm hc)

theorem coneMap_injective_iff_projective (em : ∀ P : Prop, P ∨ ¬P)
    {n q : ℕ} (hn : 2 ≤ n) (M : ProperMatrix n)
    (v : Fin (ProperClusterIndex.size n) → Fin q → CutReal)
    (hv : ∀ i j, gram v i j=M i j) :
    Function.Injective (coneMap hn v) ↔ Function.Injective (ProperTreeCoordinates.map v) := by
  rw [coneMap_injective_iff_no_collisions em hn M v hv,
    constructed_map_injective_iff_no_compatible_collisions em hn M v hv]

/-- Every arbitrary projective full-cell realization fixing the star admits
a native full-cone realization in one extra coordinate, restricting to the
original map and a constant orthogonal height on the projective slice.
Global injectivity of the two maps is equivalent. -/
theorem exists_cone_lift_of_full_cell_map (em : ∀ P : Prop, P ∨ ¬P)
    {n q : ℕ} (hn : 2 ≤ n) (f : ProjectiveTree n → Fin q → CutReal)
    (hf : PreservesFullCells f) (hs : f (star em hn)=0) :
    ∃ J : ConeTree n → Fin (q+1) → CutReal,
      PreservesFullConeCells J ∧
      (∀ x : ProjectiveTree n, J (includeProjective x)=Fin.cases (radialScale hn) (f x)) ∧
      (Function.Injective J ↔ Function.Injective f) := by
  let v := ProjectiveGramClassification.rayImages em hn f
  have hEntries := ProjectiveGramClassification.ray_gram_compatible em hn f hf hs
  have he := ProjectiveGramClassification.full_cell_map_reconstruction em hn f hf hs
  refine ⟨coneMap hn v,coneMap_preserves_full_cells em hn (gram v) hEntries v (fun _ _ => rfl),?_,?_⟩
  · intro x
    rw [coneMap_on_projective]
    rw [← he]
  · rw [coneMap_injective_iff_projective em hn (gram v) v (fun _ _ => rfl)]
    rw [← he]

end PHI1Paper.GeneralConeGram
