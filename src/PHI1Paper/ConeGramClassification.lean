module

public import PHI1Paper.ConeAxis

@[expose] public section

/-! # Classification of arbitrary actual cone realizations

Any full-cell cone isometry fixing its apex has one common orthogonal
height vector and the same proper-cluster data as a projective realization.
It is forced everywhere by mass and canonical proper-cluster coefficients.
-/

namespace PHI1Paper.ConeGramClassification

open PhiMeans.ChoiceFree PHI1ACFree
open MaskAlgebra ClusterHeights SourceCentering SourceMetric NormalizedCompletion SourceConeMetric
open PHI1Choice.FiniteGram PHI1ACFree.PSDGram
open ProperTreeCoordinates GeneralTreeGram TreeRayPoints ProjectiveGramClassification
open GeneralConeGram ConeAxis

local instance : IsOrderedRing CutReal := CutScalars.orderedRing

def centeredSlice (em : ∀ P : Prop, P ∨ ¬P) {n q : ℕ} (hn : 2 ≤ n)
    (J : ConeTree n → Fin q → CutReal) : ProjectiveTree n → Fin q → CutReal :=
  fun x => J (includeProjective x)-J (includeProjective (star em hn))

def axisVector (em : ∀ P : Prop, P ∨ ¬P) {n q : ℕ} (hn : 2 ≤ n)
    (J : ConeTree n → Fin q → CutReal) : Fin q → CutReal :=
  J (includeProjective (star em hn))

def coneRayImages (em : ∀ P : Prop, P ∨ ¬P) {n q : ℕ} (hn : 2 ≤ n)
    (J : ConeTree n → Fin q → CutReal) : Fin (ProperClusterIndex.size n) → Fin q → CutReal :=
  rayImages em hn (centeredSlice em hn J)

theorem centeredSlice_star (em : ∀ P : Prop, P ∨ ¬P) {n q : ℕ} (hn : 2 ≤ n)
    (J : ConeTree n → Fin q → CutReal) : centeredSlice em hn J (star em hn)=0 := sub_self _

theorem centeredSlice_preserves_full_cells (em : ∀ P : Prop, P ∨ ¬P)
    {n q : ℕ} (hn : 2 ≤ n) (J : ConeTree n → Fin q → CutReal)
    (hJ : PreservesFullConeCells J) : PreservesFullCells (centeredSlice em hn J) := by
  intro k F hF x y hx hy
  exact (distance_sub_same _ _ _).trans
    (hJ F hF (includeProjective x) (includeProjective y) hx hy)

theorem cone_ray_gram_compatible (em : ∀ P : Prop, P ∨ ¬P)
    {n q : ℕ} (hn : 2 ≤ n) (J : ConeTree n → Fin q → CutReal)
    (hJ : PreservesFullConeCells J) : CompatibleEntries (gram (coneRayImages em hn J)) :=
  ray_gram_compatible em hn (centeredSlice em hn J)
    (centeredSlice_preserves_full_cells em hn J hJ) (centeredSlice_star em hn J)

theorem cone_maps_same_cell_pairing (em : ∀ P : Prop, P ∨ ¬P)
    {n k q r : ℕ} (hn : 2 ≤ n)
    (J : ConeTree n → Fin q → CutReal) (G : ConeTree n → Fin r → CutReal)
    (hJ : PreservesFullConeCells J) (hG : PreservesFullConeCells G)
    (hJ0 : J (origin n)=0) (hG0 : G (origin n)=0)
    (F : Fin k → Mask n) (hF : IsHierarchy F) (x y : ConeTree n)
    (hx : LatticeSource.ThresholdSupported F x.val)
    (hy : LatticeSource.ThresholdSupported F y.val) : dot (J x) (J y)=dot (G x) (G y) := by
  have ho := origin_supported em hn F hF
  have hx0 := (hJ F hF x (origin n) hx ho).trans (hG F hF x (origin n) hx ho).symm
  have hy0 := (hJ F hF y (origin n) hy ho).trans (hG F hF y (origin n) hy ho).symm
  have hxy := (hJ F hF x y hx hy).trans (hG F hF x y hx hy).symm
  rw [hJ0,hG0] at hx0 hy0
  exact dot_eq_of_three_distances _ _ _ _ hx0 hy0 hxy

/-- The axis norm and its orthogonality are consequences of actual source
distances. They are not additional hypotheses on the input cone map. -/
theorem cone_map_axis_conditions (em : ∀ P : Prop, P ∨ ¬P)
    {n q : ℕ} (hn : 2 ≤ n) (J : ConeTree n → Fin q → CutReal)
    (hJ : PreservesFullConeCells J) (hJ0 : J (origin n)=0) :
    AxisConditions hn (axisVector em hn J) (coneRayImages em hn J) := by
  let M := IndexedCompletion.familyMatrix (@cluster n)
  obtain ⟨w,hw⟩ := CutCoordinates.exists_gram_factor em M
    (IndexedCompletion.familyMatrix_psd em hn (@cluster n))
  have hEntries : CompatibleEntries M := fun _ _ _ => rfl
  have hG : PreservesFullConeCells (GeneralConeGram.coneMap hn w) :=
    coneMap_preserves_full_cells em hn M hEntries w hw
  have hG0 := coneMap_origin em hn w
  have hmodelstar : GeneralConeGram.coneMap hn w (includeProjective (star em hn))=
      (Fin.cases (radialScale hn) (0 : Fin (ProperClusterIndex.size n) → CutReal) :
        Fin (ProperClusterIndex.size n+1) → CutReal) := by
    rw [coneMap_on_projective,map_star]
  have hcc : dot (axisVector em hn J) (axisVector em hn J)=natInverse (n.choose 2) := by
    obtain ⟨k,F,hF,hs,_⟩ := exists_hierarchy_for_tree em hn (star em hn)
    have h := cone_maps_same_cell_pairing em hn J (GeneralConeGram.coneMap hn w) hJ hG hJ0 hG0
      F hF (includeProjective (star em hn)) (includeProjective (star em hn)) hs hs
    rw [hmodelstar] at h
    change dot (axisVector em hn J) (axisVector em hn J)=
      radialScale hn*radialScale hn+dot (0 : Fin (ProperClusterIndex.size n) → CutReal) 0 at h
    rw [dot_zero_left,add_zero,radialScale_squared] at h
    exact h
  refine ⟨hcc,?_⟩
  intro i
  have hpc : dot (J (includeProjective (clusterPoint em hn i))) (axisVector em hn J)=
      natInverse (n.choose 2) := by
    obtain ⟨k,F,hF,hp,_⟩ := exists_hierarchy_for_tree em hn (clusterPoint em hn i)
    have hs := star_supported em hn F hF
    have h := cone_maps_same_cell_pairing em hn J (GeneralConeGram.coneMap hn w) hJ hG hJ0 hG0
      F hF (includeProjective (clusterPoint em hn i)) (includeProjective (star em hn)) hp hs
    rw [hmodelstar,coneMap_on_projective,map_clusterPoint] at h
    change dot (J (includeProjective (clusterPoint em hn i))) (axisVector em hn J)=
      radialScale hn*radialScale hn+dot (w i) 0 at h
    rw [dot_comm (w i) 0,dot_zero_left,add_zero,radialScale_squared] at h
    exact h
  change dot (axisVector em hn J)
    (fun t => J (includeProjective (clusterPoint em hn i)) t-axisVector em hn J t)=0
  rw [FiniteCoordinateSpan.dot_sub_right,dot_comm (axisVector em hn J) (J _),hpc,hcc,sub_self]

/-- Cone full-cell isometry forces the whole map from its common height
axis and actual cluster-point images; no radial homogeneity is assumed. -/
theorem full_cone_map_reconstruction (em : ∀ P : Prop, P ∨ ¬P)
    {n q : ℕ} (hn : 2 ≤ n) (J : ConeTree n → Fin q → CutReal)
    (hJ : PreservesFullConeCells J) (hJ0 : J (origin n)=0) :
    J=axisMap (axisVector em hn J) (coneRayImages em hn J) := by
  let c := axisVector em hn J
  let v := coneRayImages em hn J
  have hc := cone_map_axis_conditions em hn J hJ hJ0
  have hv := cone_ray_gram_compatible em hn J hJ
  have hG : PreservesFullConeCells (axisMap c v) := axisMap_preserves_full_cells em hn c v hc hv
  funext x
  obtain ⟨k,F,hF,hx,hcover⟩ := exists_hierarchy_for_cone em hn x
  have ho := origin_supported em hn F hF
  have hx0 := (hJ F hF x (origin n) hx ho).trans (hG F hF x (origin n) hx ho).symm
  rw [hJ0,axisMap_origin em hn] at hx0
  have hlandmark (p : ProjectiveTree n) (hp : LatticeSource.ThresholdSupported F p.val)
      (he : axisMap c v (includeProjective p)=J (includeProjective p)) :
      dot (J x) (J (includeProjective p))=dot (axisMap c v x) (J (includeProjective p)) := by
    have hxp := (hJ F hF x (includeProjective p) hx hp).trans
      (hG F hF x (includeProjective p) hx hp).symm
    rw [he] at hxp
    exact dot_eq_of_three_distances _ _ _ _ hx0 rfl hxp
  have hstar : dot (J x) c=dot (axisMap c v x) c := by
    exact hlandmark (star em hn) (star_supported em hn F hF) (axisMap_star em hn c v)
  change J x=combine (Fin.cases c v)
    (Fin.cases (mass x.val) (coordinates x.val))
  apply supported_landmark_rigidity em
  · have hh := congrArg (fun z : CutReal => z*z) hx0
    rw [distance_squared_recursive,distance_squared_recursive,sub_zero,sub_zero] at hh
    exact hh
  · intro j
    refine Fin.cases (fun _ => hstar) (fun i hi => ?_) j
    have hpi := clusterPoint_supported em hn F hF i (hcover i hi)
    have he : axisMap c v (includeProjective (clusterPoint em hn i))=
        J (includeProjective (clusterPoint em hn i)) := by
      rw [axisMap_clusterPoint]
      funext t
      change c t+(J (includeProjective (clusterPoint em hn i)) t-c t)=_
      ring
    have hpair := hlandmark (clusterPoint em hn i) hpi he
    change dot (J x) (fun t => J (includeProjective (clusterPoint em hn i)) t-c t)=
      dot (axisMap c v x) (fun t => J (includeProjective (clusterPoint em hn i)) t-c t)
    rw [FiniteCoordinateSpan.dot_sub_right,FiniteCoordinateSpan.dot_sub_right,hpair,hstar]

theorem full_cone_map_iff_axis_gram_formula (em : ∀ P : Prop, P ∨ ¬P)
    {n q : ℕ} (hn : 2 ≤ n) (J : ConeTree n → Fin q → CutReal) :
    (PreservesFullConeCells J ∧ J (origin n)=0) ↔
      ∃ c : Fin q → CutReal, ∃ v : Fin (ProperClusterIndex.size n) → Fin q → CutReal,
        AxisConditions hn c v ∧ CompatibleEntries (gram v) ∧ J=axisMap c v := by
  constructor
  · rintro ⟨hJ,hJ0⟩
    exact ⟨axisVector em hn J,coneRayImages em hn J,
      cone_map_axis_conditions em hn J hJ hJ0,cone_ray_gram_compatible em hn J hJ,
      full_cone_map_reconstruction em hn J hJ hJ0⟩
  · rintro ⟨c,v,hc,hv,rfl⟩
    exact ⟨axisMap_preserves_full_cells em hn c v hc hv,axisMap_origin em hn c v⟩

theorem injective_full_cone_map_iff_axis_gram_formula (em : ∀ P : Prop, P ∨ ¬P)
    {n q : ℕ} (hn : 2 ≤ n) (J : ConeTree n → Fin q → CutReal) :
    (Function.Injective J ∧ PreservesFullConeCells J ∧ J (origin n)=0) ↔
      ∃ c : Fin q → CutReal, ∃ v : Fin (ProperClusterIndex.size n) → Fin q → CutReal,
        AxisConditions hn c v ∧ CompatibleEntries (gram v) ∧
          NoCompatibleCollisions (gram v) ∧ J=axisMap c v := by
  constructor
  · rintro ⟨hi,hJ,hJ0⟩
    obtain ⟨c,v,hc,hv,he⟩ := (full_cone_map_iff_axis_gram_formula em hn J).mp ⟨hJ,hJ0⟩
    refine ⟨c,v,hc,hv,?_,he⟩
    apply (axisMap_injective_iff_no_collisions em hn c v hc).mp
    rwa [← he]
  · rintro ⟨c,v,hc,hv,hnc,rfl⟩
    exact ⟨(axisMap_injective_iff_no_collisions em hn c v hc).mpr hnc,
      axisMap_preserves_full_cells em hn c v hc hv,axisMap_origin em hn c v⟩

end PHI1Paper.ConeGramClassification
