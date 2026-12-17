module

public import PHI1Paper.ConeGramClassification

@[expose] public section

/-! # Prescribed-dimension finite Gram criterion for the actual full cone

The cone matrix is the explicit block diagonal augmentation of the proper
projective matrix by the nonzero height entry `1/N`. Its algebraic row rank,
defined independently of any realization, is the exact target bound.
-/

namespace PHI1Paper.ConeFiniteGram

open PhiMeans.ChoiceFree PHI1ACFree
open MaskAlgebra SourceCentering NormalizedCompletion SourceConeMetric
open PHI1Choice.FiniteGram PHI1ACFree.PSDGram
open ProperTreeCoordinates GeneralTreeGram TreeRayPoints ProjectiveGramClassification
open GeneralConeGram ConeAxis ConeGramClassification

def augmented {n : ℕ} (M : ProperMatrix n) :
    Fin (ProperClusterIndex.size n+1) → Fin (ProperClusterIndex.size n+1) → CutReal :=
  Fin.cases (Fin.cases (natInverse (n.choose 2)) (fun _ => 0))
    (fun i => Fin.cases 0 (M i))

theorem gram_axis_family {n q : ℕ} (hn : 2 ≤ n) (M : ProperMatrix n)
    (c : Fin q → CutReal) (v : Fin (ProperClusterIndex.size n) → Fin q → CutReal)
    (hc : AxisConditions hn c v) (hv : ∀ i j, gram v i j=M i j) :
    ∀ i j, gram (Fin.cases c v) i j=augmented M i j := by
  intro i j
  refine Fin.cases (fun j => ?_) (fun a j => ?_) i j
  · refine Fin.cases hc.1 (fun b => hc.2 b) j
  · refine Fin.cases ?_ (fun b => hv a b) j
    exact (dot_comm (v a) c).trans (hc.2 a)

theorem axis_data_of_augmented_factor {n q : ℕ} (hn : 2 ≤ n) (M : ProperMatrix n)
    (z : Fin (ProperClusterIndex.size n+1) → Fin q → CutReal)
    (hz : ∀ i j, gram z i j=augmented M i j) :
    AxisConditions hn (z 0) (fun i => z i.succ) ∧
      ∀ i j, gram (fun i => z i.succ) i j=M i j :=
  ⟨⟨hz 0 0,fun i => hz 0 i.succ⟩,fun i j => hz i.succ j.succ⟩

theorem augmented_positiveSemidefinite_iff (em : ∀ P : Prop, P ∨ ¬P)
    {n : ℕ} (hn : 2 ≤ n) (M : ProperMatrix n) :
    PositiveSemidefinite (augmented M) ↔ PositiveSemidefinite M := by
  constructor
  · intro hM
    exact SharpGramFactor.principal_positiveSemidefinite (augmented M) hM Fin.succ
  · intro hM
    obtain ⟨w,hw⟩ := CutCoordinates.exists_gram_factor em M hM
    let c : Fin (ProperClusterIndex.size n+1) → CutReal := Fin.cases (radialScale hn) 0
    let v : Fin (ProperClusterIndex.size n) → Fin (ProperClusterIndex.size n+1) → CutReal :=
      fun i => Fin.cases 0 (w i)
    have hc : AxisConditions hn c v := by
      constructor
      · change radialScale hn*radialScale hn+dot (0 : Fin (ProperClusterIndex.size n) → CutReal) 0=_
        rw [dot_zero_left,add_zero,radialScale_squared]
      · intro i
        change radialScale hn*0+dot (0 : Fin (ProperClusterIndex.size n) → CutReal) (w i)=0
        rw [mul_zero,dot_zero_left,add_zero]
    have hv (i j : Fin (ProperClusterIndex.size n)) : gram v i j=M i j := by
      change (0 : CutReal)*0+dot (w i) (w j)=M i j
      rw [mul_zero,zero_add]
      exact hw i j
    exact CutEuclideanGram.positiveSemidefinite_of_factor (augmented M) (Fin.cases c v)
      (gram_axis_family hn M c v hc hv)

theorem centeredSlice_axisMap (em : ∀ P : Prop, P ∨ ¬P)
    {n q : ℕ} (hn : 2 ≤ n) (c : Fin q → CutReal)
    (v : Fin (ProperClusterIndex.size n) → Fin q → CutReal) :
    centeredSlice em hn (axisMap c v)=ProperTreeCoordinates.map v := by
  funext x
  unfold centeredSlice
  rw [axisMap_on_projective,axisMap_star]
  funext j
  change (c j+ProperTreeCoordinates.map v x j)-c j=ProperTreeCoordinates.map v x j
  ring

theorem coneRayImages_axisMap (em : ∀ P : Prop, P ∨ ¬P)
    {n q : ℕ} (hn : 2 ≤ n) (c : Fin q → CutReal)
    (v : Fin (ProperClusterIndex.size n) → Fin q → CutReal) :
    coneRayImages em hn (axisMap c v)=v := by
  unfold coneRayImages
  rw [centeredSlice_axisMap,rayImages_map]

/-- Exact prescribed-matrix criterion in every target dimension for arbitrary
actual full-cone isometries fixing the apex. -/
theorem exists_actual_full_cone_map_iff (em : ∀ P : Prop, P ∨ ¬P)
    {n q : ℕ} (hn : 2 ≤ n) (M : ProperMatrix n) :
    (∃ J : ConeTree n → Fin q → CutReal,
      PreservesFullConeCells J ∧ J (origin n)=0 ∧
        ∀ i j, gram (coneRayImages em hn J) i j=M i j) ↔
      PositiveSemidefinite M ∧ SharpGramFactor.RankAtMost (augmented M) q ∧ CompatibleEntries M := by
  constructor
  · rintro ⟨J,hJ,hJ0,hM⟩
    have hc := cone_map_axis_conditions em hn J hJ hJ0
    have hfactor := (SharpGramFactor.factor_iff_positiveSemidefinite_rank_bound em (augmented M)).mp
      ⟨Fin.cases (axisVector em hn J) (coneRayImages em hn J),
        gram_axis_family hn M _ _ hc hM⟩
    have hEntries := cone_ray_gram_compatible em hn J hJ
    refine ⟨(augmented_positiveSemidefinite_iff em hn M).mp hfactor.1,hfactor.2,?_⟩
    intro i j hij
    rw [← hM i j]
    exact hEntries i j hij
  · rintro ⟨hPSD,hRank,hEntries⟩
    obtain ⟨z,hz⟩ := SharpGramFactor.exists_factor_of_rank_bound em (augmented M)
      ((augmented_positiveSemidefinite_iff em hn M).mpr hPSD) hRank
    obtain ⟨hc,hv⟩ := axis_data_of_augmented_factor hn M z hz
    have hVE : CompatibleEntries (gram (fun i => z i.succ)) := by
      intro i j hij
      rw [hv]
      exact hEntries i j hij
    refine ⟨axisMap (z 0) (fun i => z i.succ),
      axisMap_preserves_full_cells em hn _ _ hc hVE,axisMap_origin em hn _ _,?_⟩
    rw [coneRayImages_axisMap]
    exact hv

/-- The complete actual-source finite criterion adds exactly the same
compatible-cone collision condition as in the projective classification. -/
theorem exists_actual_injective_full_cone_map_iff (em : ∀ P : Prop, P ∨ ¬P)
    {n q : ℕ} (hn : 2 ≤ n) (M : ProperMatrix n) :
    (∃ J : ConeTree n → Fin q → CutReal,
      Function.Injective J ∧ PreservesFullConeCells J ∧ J (origin n)=0 ∧
        ∀ i j, gram (coneRayImages em hn J) i j=M i j) ↔
      PositiveSemidefinite M ∧ SharpGramFactor.RankAtMost (augmented M) q ∧
        CompatibleEntries M ∧ NoCompatibleCollisions M := by
  constructor
  · rintro ⟨J,hi,hJ,hJ0,hM⟩
    obtain ⟨hPSD,hRank,hEntries⟩ := (exists_actual_full_cone_map_iff em hn M).mp ⟨J,hJ,hJ0,hM⟩
    have hc := cone_map_axis_conditions em hn J hJ hJ0
    have he := full_cone_map_reconstruction em hn J hJ hJ0
    have hinj : Function.Injective (axisMap (axisVector em hn J) (coneRayImages em hn J)) := by
      rwa [← he]
    have hCollision := (axisMap_injective_iff_no_collisions em hn _ _ hc).mp hinj
    have hGram : gram (coneRayImages em hn J)=M := funext (fun i => funext (hM i))
    rw [hGram] at hCollision
    exact ⟨hPSD,hRank,hEntries,hCollision⟩
  · rintro ⟨hPSD,hRank,hEntries,hCollision⟩
    obtain ⟨z,hz⟩ := SharpGramFactor.exists_factor_of_rank_bound em (augmented M)
      ((augmented_positiveSemidefinite_iff em hn M).mpr hPSD) hRank
    obtain ⟨hc,hv⟩ := axis_data_of_augmented_factor hn M z hz
    have hGram : gram (fun i => z i.succ)=M := funext (fun i => funext (hv i))
    have hVE : CompatibleEntries (gram (fun i => z i.succ)) := by rwa [hGram]
    have hVC : NoCompatibleCollisions (gram (fun i => z i.succ)) := by rwa [hGram]
    refine ⟨axisMap (z 0) (fun i => z i.succ),
      (axisMap_injective_iff_no_collisions em hn _ _ hc).mpr hVC,
      axisMap_preserves_full_cells em hn _ _ hc hVE,axisMap_origin em hn _ _,?_⟩
    rw [coneRayImages_axisMap]
    exact hv

end PHI1Paper.ConeFiniteGram
