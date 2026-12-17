module

public import PHI1Paper.SourceEntryContinuity
public import PHI1Paper.TreeSourceCompactness
public import PHI1Paper.TreeAmbientNormalization

@[expose] public section

/-! # Continuity of the actual canonical coefficients and all full-cell maps

The formula uses only finite suprema, subtraction, Boolean Möbius inversion,
and finite linear combinations. Thus every full-cell map in the actual
classification has an explicit global rational continuity modulus.
-/
namespace PHI1Paper.TreeCoefficientContinuity

open PhiMeans.ChoiceFree BracketedReal CutEuclidean PHI1ACFree
open MaskAlgebra ClusterHeights SourceCentering SourceConeMetric SourceEuclidean NormalizedCompletion
open PHI1ACFree.CompactAnalysis PHI1Choice.FiniteGram
open FiniteCoordinateCompactness FiniteCutContinuity SourceEntryContinuity TreeSourceCompactness
open ProperTreeCoordinates GeneralTreeGram ProjectiveGramClassification TreeRayPoints
open GeneralConeGram ConeAxis ConeGramClassification TreeAmbientNormalization
local notation "C" => CutReal
local notation "Q" => ConstructiveRational
private local instance : IsOrderedRing C := CutScalars.orderedRing
private local instance (priority := 2500) : IsOrderedRing Q :=
  BracketedReal.orderedRingOfStrictLinearOrder
private local instance (priority := 2500) : NoMaxOrder Q :=
  ⟨fun a => ⟨a+1,lt_add_of_pos_right a ConstructiveRational.zero_lt_fraction_one⟩⟩

universe u
variable {X : Type u} {dx : DistanceData C X}

private instance memberDecision {n : ℕ} (a : Fin n) (A : Mask n) :
    Decidable (Member a A) := inferInstanceAs (Decidable (bit A a=true))

theorem scalar_supFin {m : ℕ} (f : Fin m → X → C)
    (hf : ∀ i, ScalarModulus dx (f i)) :
    ScalarModulus dx (fun x => LatticeSource.supFin (fun i => f i x)) := by
  induction m with
  | zero => exact scalar_const dx 0
  | succ m ih => exact scalar_sup (hf 0) (ih (fun i => f i.succ) (fun i => hf i.succ))

theorem scalar_mobius {m : ℕ} (f : Mask m → X → C)
    (hf : ∀ A, ScalarModulus dx (f A)) (A : Mask m) :
    ScalarModulus dx (fun x => mobius (fun B => f B x) A) := by
  induction m with
  | zero => exact hf PUnit.unit
  | succ m ih =>
    rcases A with ⟨b,A⟩
    cases b
    · exact ih (fun B x => f (false,B) x-f (true,B) x)
        (fun B => scalar_sub (hf (false,B)) (hf (true,B))) A
    · exact ih (fun B => f (true,B)) (fun B => hf (true,B)) A

theorem height_scalarModulus {n : ℕ} (a : X → SourceCentering.Matrix C n)
    (ha : ∀ i j, ScalarModulus dx (fun x => a x i j)) (A : Mask n) :
    ScalarModulus dx (fun x => LatticeSource.height (a x) A) := by
  apply scalar_supFin
  intro i
  apply scalar_supFin
  intro j
  by_cases h : Member i A ∧ Member j A
  · simpa only [if_pos h] using ha i j
  · simpa only [if_neg h] using scalar_const dx (0 : C)

theorem coefficients_scalarModulus {n : ℕ} (a : X → SourceCentering.Matrix C n)
    (ha : ∀ i j, ScalarModulus dx (fun x => a x i j)) (A : Mask n) :
    ScalarModulus dx (fun x => NativeClusterCoefficients.coefficients (a x) A) := by
  unfold NativeClusterCoefficients.coefficients LatticeSource.canonicalCoefficients
  by_cases hA : Proper A
  · simp only [if_pos hA]
    exact scalar_mobius _ (fun B => scalar_sub
      (height_scalarModulus a ha (full n)) (height_scalarModulus a ha B)) A
  · simp only [if_neg hA]
    exact scalar_const dx 0

theorem beta_scalarModulus {n : ℕ} (a : X → SourceCentering.Matrix C n)
    (ha : ∀ i j, ScalarModulus dx (fun x => a x i j)) (A : Mask n) :
    ScalarModulus dx (fun x => beta (a x) A) :=
  scalar_mul_const (denominator A : C) (coefficients_scalarModulus a ha A)

theorem mass_scalarModulus {n : ℕ} (a : X → SourceCentering.Matrix C n)
    (ha : ∀ i j, ScalarModulus dx (fun x => a x i j)) :
    ScalarModulus dx (fun x => mass (a x)) :=
  scalar_mul_const (natInverse 2)
    (scalar_finSum (fun i x => finSum (fun j => a x i j))
      (fun i => scalar_finSum (fun j x => a x i j) (ha i)))

theorem combine_scalarModulus {m q : ℕ} (v : Fin m → Fin q → C) (a : X → Fin m → C)
    (ha : ∀ i, ScalarModulus dx (fun x => a x i)) (j : Fin q) :
    ScalarModulus dx (fun x => combine v (a x) j) := by
  have hh := scalar_finSum (fun i x => v i j*a x i)
    (fun i => scalar_mul_const (v i j) (ha i))
  simpa only [PSDGram.combine_apply,IndexedCompletion.dot_eq_finSum,mul_comm] using hh

theorem cone_coefficients_scalarModulus {n : ℕ} (i : Fin (ProperClusterIndex.size n)) :
    ScalarModulus (treeDistanceData n) (fun x : ConeTree n => coordinates x.val i) :=
  beta_scalarModulus (fun x : ConeTree n => x.val) entry_scalarModulus (cluster i)

theorem projective_entry_scalarModulus {n : ℕ} (i j : Fin n) :
    ScalarModulus (projectiveDistanceData n) (fun x : ProjectiveTree n => x.val i j) := by
  intro ε hε
  refine ⟨ε,hε,fun x _ y _ hxy => ?_⟩
  exact (entry_difference_le_distance (includeProjective x) (includeProjective y) i j).trans hxy

theorem projective_coefficients_scalarModulus {n : ℕ} (i : Fin (ProperClusterIndex.size n)) :
    ScalarModulus (projectiveDistanceData n) (fun x : ProjectiveTree n => coordinates x.val i) :=
  beta_scalarModulus (fun x : ProjectiveTree n => x.val) projective_entry_scalarModulus (cluster i)

/-- Every supplied vector family gives an actual uniformly continuous projective coefficient map. -/
theorem projectiveMap_metricModulus {n q : ℕ}
    (v : Fin (ProperClusterIndex.size n) → Fin q → C) :
    MetricModulus (projectiveDistanceData n) distanceData Set.univ (ProperTreeCoordinates.map v) :=
  metricModulus_of_coordinates _
    (combine_scalarModulus v (fun x : ProjectiveTree n => coordinates x.val)
      projective_coefficients_scalarModulus)

theorem axisMap_metricModulus {n q : ℕ} (c : Fin q → C)
    (v : Fin (ProperClusterIndex.size n) → Fin q → C) :
    MetricModulus (treeDistanceData n) distanceData Set.univ (axisMap c v) := by
  apply metricModulus_of_coordinates
  intro j
  have hm := scalar_mul_const (c j)
    (mass_scalarModulus (fun x : ConeTree n => x.val) entry_scalarModulus)
  have hv := combine_scalarModulus v (fun x : ConeTree n => coordinates x.val)
    cone_coefficients_scalarModulus j
  simpa only [axisMap,axisCoordinates,mul_comm] using scalar_add hm hv

/-- No continuity assumption has to be added to the actual full-cell hypothesis. -/
theorem full_cell_map_metricModulus (em : ∀ P : Prop, P ∨ ¬P)
    {n q : ℕ} (hn : 2 ≤ n) (f : ProjectiveTree n → Fin q → C)
    (hf : PreservesFullCells f) :
    MetricModulus (projectiveDistanceData n) distanceData Set.univ f := by
  have hc := projectiveMap_metricModulus (rayImages em hn (projectiveCentered em hn f))
  rw [← full_cell_map_reconstruction em hn (projectiveCentered em hn f)
    (projectiveCentered_full_cells em hn f hf) (projectiveCentered_star em hn f)] at hc
  intro ε hε
  obtain ⟨δ,hδ,hh⟩ := hc ε hε
  refine ⟨δ,hδ,fun x hx y hy hxy => ?_⟩
  have h := hh x hx y hy hxy
  change distanceData.dist (f x-f (star em hn)) (f y-f (star em hn))≤_ at h
  rwa [ConeAxis.distance_sub_same] at h

theorem full_cone_map_metricModulus (em : ∀ P : Prop, P ∨ ¬P)
    {n q : ℕ} (hn : 2 ≤ n) (J : ConeTree n → Fin q → C)
    (hJ : PreservesFullConeCells J) :
    MetricModulus (treeDistanceData n) distanceData Set.univ J := by
  have hc := axisMap_metricModulus (axisVector em hn (coneCentered J))
    (coneRayImages em hn (coneCentered J))
  rw [← full_cone_map_reconstruction em hn (coneCentered J)
    (coneCentered_full_cells J hJ) (coneCentered_origin J)] at hc
  intro ε hε
  obtain ⟨δ,hδ,hh⟩ := hc ε hε
  refine ⟨δ,hδ,fun x hx y hy hxy => ?_⟩
  have h := hh x hx y hy hxy
  change distanceData.dist (J x-J (origin n)) (J y-J (origin n))≤_ at h
  rwa [ConeAxis.distance_sub_same] at h

theorem full_cell_map_continuous (em : ∀ P : Prop, P ∨ ¬P)
    {n q : ℕ} (hn : 2 ≤ n) (f : ProjectiveTree n → Fin q → C)
    (hf : PreservesFullCells f) :
    @Continuous _ _ (cutDistanceTopology (projectiveDistanceData n))
      (cutDistanceTopology (distanceData : DistanceData C (Fin q → C))) f :=
  metricModulus_continuous (full_cell_map_metricModulus em hn f hf)

theorem full_cone_map_continuous (em : ∀ P : Prop, P ∨ ¬P)
    {n q : ℕ} (hn : 2 ≤ n) (J : ConeTree n → Fin q → C)
    (hJ : PreservesFullConeCells J) :
    @Continuous _ _ (cutDistanceTopology (treeDistanceData n))
      (cutDistanceTopology (distanceData : DistanceData C (Fin q → C))) J :=
  metricModulus_continuous (full_cone_map_metricModulus em hn J hJ)

end PHI1Paper.TreeCoefficientContinuity
