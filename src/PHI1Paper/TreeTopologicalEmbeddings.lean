module

public import PHI1Paper.TreeCoefficientContinuity
public import PHI1Paper.CutCompactEmbedding
public import PHI1Paper.TreeSourceProperness

@[expose] public section

/-! # Actual topological embeddings in the full-cell Gram classification

Projective compactness gives inverse continuity. For the unprojectivized
cone, full-cell preservation also preserves every distance from the apex;
this confines each target neighborhood to a compact source ball. Thus
injectivity is sufficient for a topological embedding in both actual sources.
-/
namespace PHI1Paper.TreeTopologicalEmbeddings

open PhiMeans.ChoiceFree BracketedReal CutEuclidean PHI1ACFree Set
open SourceCentering SourceConeMetric SourceEuclidean
open PHI1ACFree.CompactAnalysis PHI1Choice.FiniteGram PSDGram
open FiniteCoordinateCompactness FiniteCutContinuity TreeSourceCompactness TreeSourceProperness
open CutCompactEmbedding TreeCoefficientContinuity
open GeneralTreeGram ProjectiveGramClassification TreeRayPoints TreeGramCollisionCriterion
open GeneralConeGram ConeAxis ConeGramClassification ConeFiniteGram
local notation "C" => CutReal
local notation "Q" => ConstructiveRational
private local instance (priority := 2500) : IsOrderedRing Q :=
  BracketedReal.orderedRingOfStrictLinearOrder
private local instance (priority := 2500) : NoMaxOrder Q :=
  ⟨fun a => ⟨a+1,lt_add_of_pos_right a ConstructiveRational.zero_lt_fraction_one⟩⟩
private local instance : IsOrderedRing C := CutScalars.orderedRing

/-- Actual normalized tree maps need no extra continuity or inverse-continuity hypothesis. -/
theorem projective_full_cell_injective_embedding (em : ∀ P : Prop, P ∨ ¬P)
    {n q : ℕ} (hn : 2≤n) (f : ProjectiveTree n → Fin q → C)
    (hf : PreservesFullCells f) (hi : Function.Injective f) :
    IsCutEmbedding (projectiveDistanceData n) distanceData f :=
  compact_injective_isCutEmbedding em (projectiveTree_compact em n)
    (full_cell_map_metricModulus em hn f hf) hi

/-- The apex belongs to every full cone cell, so radial distances are preserved globally. -/
theorem full_cone_map_apex_distance (em : ∀ P : Prop, P ∨ ¬P)
    {n q : ℕ} (hn : 2≤n) (J : ConeTree n → Fin q → C)
    (hJ : PreservesFullConeCells J) (x : ConeTree n) :
    distanceData.dist (J (origin n)) (J x)=(treeDistanceData n).dist (origin n) x := by
  obtain ⟨k,F,hF,hx,hcover⟩ := exists_hierarchy_for_cone em hn x
  exact hJ F hF (origin n) x (origin_supported em hn F hF) hx

/-- Each target neighborhood is captured in one compact source ball. -/
theorem cone_full_cell_injective_inverseModulus (em : ∀ P : Prop, P ∨ ¬P)
    {n q : ℕ} (hn : 2≤n) (J : ConeTree n → Fin q → C)
    (hJ : PreservesFullConeCells J) (hi : Function.Injective J) (x : ConeTree n) :
    InverseModulusAt (treeDistanceData n) distanceData univ J x := by
  let R : C := distanceData.dist (J (origin n)) (J x)+1
  let K : Set (ConeTree n) := {y | (treeDistanceData n).dist (origin n) y≤R}
  have hx : x∈K := by
    change (treeDistanceData n).dist (origin n) x≤R
    rw [← full_cone_map_apex_distance em hn J hJ x]
    exact le_add_of_nonneg_right (show (0 : C)≤1 from zero_le_one)
  have hK := coneTree_closedBall_compact em n (origin n) R
  have hMod := full_cone_map_metricModulus em hn J hJ
  have hModK : MetricModulus (treeDistanceData n) distanceData K J := by
    intro ε hε
    obtain ⟨δ,hδ,hh⟩ := hMod ε hε
    exact ⟨δ,hδ,fun a _ b _ hab => hh a trivial b trivial hab⟩
  have hinv := compact_injective_inverseModulus em hK hModK hi hx
  intro ε hε
  obtain ⟨δ,hδ,hh⟩ := hinv ε hε
  refine ⟨min δ 1,lt_min hδ ConstructiveRational.zero_lt_fraction_one,fun y _ hxy => ?_⟩
  have hy : y∈K := by
    change (treeDistanceData n).dist (origin n) y≤R
    rw [← full_cone_map_apex_distance em hn J hJ y]
    have hb : distanceData.dist (J x) (J y)≤(1 : C) := by
      have hh := hxy.trans (ofBase_le_iff.mpr (min_le_right δ (1 : Q)))
      exact hh
    exact (distanceData.triangle (J (origin n)) (J x) (J y)).trans
      (BracketedReal.add_le_add le_rfl hb)
  exact hh y hy (hxy.trans (ofBase_le_iff.mpr (min_le_left δ (1 : Q))))

theorem cone_full_cell_injective_embedding (em : ∀ P : Prop, P ∨ ¬P)
    {n q : ℕ} (hn : 2≤n) (J : ConeTree n → Fin q → C)
    (hJ : PreservesFullConeCells J) (hi : Function.Injective J) :
    IsCutEmbedding (treeDistanceData n) distanceData J :=
  isCutEmbedding_of_inverseModulus (full_cone_map_metricModulus em hn J hJ) hi
    (cone_full_cell_injective_inverseModulus em hn J hJ hi)

theorem projective_full_cell_embedding_iff_injective (em : ∀ P : Prop, P ∨ ¬P)
    {n q : ℕ} (hn : 2≤n) (f : ProjectiveTree n → Fin q → C)
    (hf : PreservesFullCells f) :
    IsCutEmbedding (projectiveDistanceData n) distanceData f ↔ Function.Injective f :=
  ⟨fun h => h.1,projective_full_cell_injective_embedding em hn f hf⟩

theorem cone_full_cell_embedding_iff_injective (em : ∀ P : Prop, P ∨ ¬P)
    {n q : ℕ} (hn : 2≤n) (J : ConeTree n → Fin q → C)
    (hJ : PreservesFullConeCells J) :
    IsCutEmbedding (treeDistanceData n) distanceData J ↔ Function.Injective J :=
  ⟨fun h => h.1,cone_full_cell_injective_embedding em hn J hJ⟩

/-- The prescribed-matrix criterion now classifies actual topological embeddings in every target dimension. -/
theorem exists_actual_projective_embedding_iff (em : ∀ P : Prop, P ∨ ¬P)
    {n q : ℕ} (hn : 2≤n) (M : ProperMatrix n) :
    (∃ f : ProjectiveTree n → Fin q → C,
      IsCutEmbedding (projectiveDistanceData n) distanceData f ∧
      PreservesFullCells f ∧ f (star em hn)=0 ∧
      ∀ i j, gram (rayImages em hn f) i j=M i j) ↔
    PositiveSemidefinite M ∧ SharpGramFactor.RankAtMost M q ∧
      CompatibleEntries M ∧ NoCompatibleCollisions M := by
  rw [← exists_actual_injective_full_cell_map_iff em hn M]
  constructor
  · rintro ⟨f,he,hf,hs,hM⟩
    exact ⟨f,he.1,hf,hs,hM⟩
  · rintro ⟨f,hi,hf,hs,hM⟩
    exact ⟨f,projective_full_cell_injective_embedding em hn f hf hi,hf,hs,hM⟩

theorem exists_actual_cone_embedding_iff (em : ∀ P : Prop, P ∨ ¬P)
    {n q : ℕ} (hn : 2≤n) (M : ProperMatrix n) :
    (∃ J : ConeTree n → Fin q → C,
      IsCutEmbedding (treeDistanceData n) distanceData J ∧
      PreservesFullConeCells J ∧ J (origin n)=0 ∧
      ∀ i j, gram (coneRayImages em hn J) i j=M i j) ↔
    PositiveSemidefinite M ∧ SharpGramFactor.RankAtMost (augmented M) q ∧
      CompatibleEntries M ∧ NoCompatibleCollisions M := by
  rw [← exists_actual_injective_full_cone_map_iff em hn M]
  constructor
  · rintro ⟨J,he,hJ,hJ0,hM⟩
    exact ⟨J,he.1,hJ,hJ0,hM⟩
  · rintro ⟨J,hi,hJ,hJ0,hM⟩
    exact ⟨J,cone_full_cell_injective_embedding em hn J hJ hi,hJ,hJ0,hM⟩

end PHI1Paper.TreeTopologicalEmbeddings
