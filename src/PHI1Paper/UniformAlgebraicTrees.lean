module
public import PHI1Paper.TranspositionReduction
public import PHI1Paper.AlgebraicArrays

@[expose] public section

namespace PHI1Paper.UniformAlgebraicTrees
open BranchRestriction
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


open ConeAmbientClassification TreeExactGroupRealization TreeGramStabilizers TreeRayPoints
open SourceCentering SourceConeMetric GeneralConeGram ConeAxis ConeGramClassification ConeFiniteGram
open CutCompactEmbedding TreeTopologicalEmbeddings AlgebraicSelection
variable (em : ∀ P : Prop, P ∨ ¬ P) (hn : 2 ≤ n) (G : Subgroup (P n))

def Valid (v : Family n q) : Prop :=
  CompatibleEntries (gram v) ∧ NoCompatibleCollisions (gram v) ∧ stabilizer (gram v) = G

def ConeValid (z : Fin (ProperClusterIndex.size n + 1) → Coordinates q) : Prop :=
  AxisConditions hn (z 0) (fun i => z i.succ) ∧ Valid G (fun i => z i.succ)

theorem projective_system :
    ExactProjectiveRealization em hn G q ↔ ∃ v : Family n q, Valid G v := by
  constructor
  · rintro ⟨M,hM,hg⟩
    obtain ⟨hp,hr,hc,hv,_⟩ := (projective_equivariant_realization_iff em _ _ _).mp hM
    obtain ⟨v,he⟩ := exists_factor_of_rank_bound em M hp hr
    have e : gram v=M := funext (fun i => funext (he i))
    refine ⟨v,?_⟩; rw [Valid,e]; exact ⟨hc,hv,hg⟩
  · rintro ⟨v,hc,hv,hg⟩
    have h := (factor_iff_positiveSemidefinite_rank_bound em (gram v) (d:=q)).mp ⟨v,fun _ _ => rfl⟩
    refine ⟨gram v,(projective_equivariant_realization_iff em _ _ _).mpr ⟨h.1,h.2,hc,hv,?_⟩,hg⟩
    intro σ
    exact (show σ.val ∈ stabilizer (gram v) from hg.symm ▸ σ.property)

theorem cone_system :
    ExactConeRealization em hn G q ↔
      ∃ z : Fin (ProperClusterIndex.size n+1) → Coordinates q, ConeValid hn G z := by
  constructor
  · rintro ⟨M,hM,hg⟩
    obtain ⟨hp,hr,hc,hv,_⟩ := (cone_equivariant_realization_iff em _ _ _).mp hM
    obtain ⟨z,he⟩ := exists_factor_of_rank_bound em _ ((augmented_positiveSemidefinite_iff em hn M).mpr hp) hr
    obtain ⟨ha,hz⟩ := axis_data_of_augmented_factor hn M z he
    have e : gram (fun i => z i.succ)=M := funext (fun i => funext (hz i))
    refine ⟨z,ha,?_⟩; rw [Valid,e]; exact ⟨hc,hv,hg⟩
  · rintro ⟨z,ha,hc,hv,hg⟩
    let v : Family n q := fun i => z i.succ
    let J := axisMap (z 0) v
    have he : gram (coneRayImages em hn J)=gram v := by unfold J; rw [coneRayImages_axisMap]
    obtain ⟨p,r,c,t⟩ := (exists_actual_injective_full_cone_map_iff em hn (gram v) (q:=q)).mp
      ⟨J,(axisMap_injective_iff_no_collisions em hn _ _ ha).mpr hv,
        axisMap_preserves_full_cells em hn _ _ ha hc,axisMap_origin em hn _ _,
        fun i j => congrFun (congrFun he i) j⟩
    refine ⟨gram v,(cone_equivariant_realization_iff em _ _ _).mpr ⟨p,r,c,t,?_⟩,hg⟩
    intro σ
    exact (show σ.val ∈ stabilizer (gram v) from hg.symm ▸ σ.property)

def Available (q : ℕ) := ∃ v : Family n q, All (All Algebraic) v ∧ Valid G v
def ConeAvailable (q : ℕ) :=
  ∃ z : Fin (ProperClusterIndex.size n+1) → Coordinates q, All (All Algebraic) z ∧ ConeValid hn G z

def rays (h : Available G q) : Family n q := (matrix em _ q).pick (Valid G) h
def chosen (h : Available G q) := ProperTreeCoordinates.map (rays em G h)
def rows (h : ConeAvailable hn G q) : Fin (ProperClusterIndex.size n+1) → Coordinates q :=
  (matrix em _ q).pick (ConeValid hn G) h
def chosenCone (h : ConeAvailable hn G q) :=
  axisMap (rows em hn G h 0) (fun i => rows em hn G h i.succ)

/-- A single definition in all dimensions, with the literal group of
available ambient orthogonal symmetries. The input is a proposition. -/
theorem chosen_spec (h : Available G q) :
    let f := chosen em G h
    All (All Algebraic) (rayImages em hn f) ∧
    PreservesFullCells f ∧ f (star em hn)=0 ∧
    IsCutEmbedding (TreeSourceCompactness.projectiveDistanceData n) CutEuclidean.distanceData f ∧
    ∀ σ : P n, σ∈G ↔ ∃ T : Coordinates q ≃ₗ[C] Coordinates q,
      PreservesPairing T ∧ ∀ x, T (f x)=f (NormalizedTreeSymmetry.projectiveRelabel σ x) := by
  have hu : All (All Algebraic) (rays em G h) ∧ Valid G (rays em G h) :=
    (matrix em _ q).ok (Valid G) h
  obtain ⟨ha,hc,hv,hg⟩ := hu
  have hi := constructed_map_injective_of_no_collisions em hn _ hv (rays em G h) (fun _ _ => rfl)
  have hf : PreservesFullCells (ProperTreeCoordinates.map (rays em G h)) := constructed_map_preserves_full_cells em hn _ hc (rays em G h) (fun _ _ => rfl)
  have hs := map_star em hn (rays em G h)
  refine ⟨?_,hf,hs,projective_full_cell_injective_embedding em hn _ hf hi,?_⟩
  · rw [chosen,rayImages_map]; exact ha
  · intro σ
    have he := projective_mem_stabilizer_iff_available em hn _ hf hs σ
    rw [rayImages_map,hg] at he
    exact he

theorem chosenCone_spec (h : ConeAvailable hn G q) :
    let J := chosenCone em hn G h
    All Algebraic (rows em hn G h 0) ∧ All (All Algebraic) (coneRayImages em hn J) ∧
    PreservesFullConeCells J ∧ J (origin n)=0 ∧
    IsCutEmbedding (SourceEuclidean.treeDistanceData n) CutEuclidean.distanceData J ∧
    ∀ σ : P n, σ∈G ↔ ∃ T : Coordinates q ≃ₗ[C] Coordinates q,
      PreservesPairing T ∧ ∀ x, T (J x)=J (coneRelabel σ x) := by
  let z := rows em hn G h
  let v : Family n q := fun i => z i.succ
  have hu : All (All Algebraic) z ∧ ConeValid hn G z := (matrix em _ q).ok (ConeValid hn G) h
  obtain ⟨ha,hax,hc,hv,hg⟩ := hu
  have hi := (axisMap_injective_iff_no_collisions em hn (z 0) v hax).mpr hv
  have hf : PreservesFullConeCells (axisMap (z 0) v) := axisMap_preserves_full_cells em hn _ _ hax hc
  have hs := axisMap_origin em hn (z 0) v
  refine ⟨ha 0,?_,hf,hs,cone_full_cell_injective_embedding em hn _ hf hi,?_⟩
  · rw [chosenCone,coneRayImages_axisMap]; exact fun i => ha i.succ
  · intro σ
    have he := cone_mem_stabilizer_iff_available em hn _ hf hs σ
    rw [coneRayImages_axisMap,hg] at he
    exact he

end PHI1Paper.UniformAlgebraicTrees
