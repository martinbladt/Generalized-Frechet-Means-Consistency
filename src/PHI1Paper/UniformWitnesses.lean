module
public import PHI1Paper.AlgebraicGram

@[expose] public section
namespace PHI1Paper.Specialize
open PhiMeans.ChoiceFree PHI1ACFree CompactAnalysis
open AlgebraicSelection
set_option autoImplicit false
set_option maxHeartbeats 1300000
set_option maxRecDepth 5000
local notation "C" => CutReal
local notation "Q" => ConstructiveRational
local notation "q" => (BracketedReal.ofBase : Q → C)
private local instance : IsOrderedRing C := CutScalars.orderedRing
private local instance (priority := 2500) : IsOrderedRing Q :=
  BracketedReal.orderedRingOfStrictLinearOrder
private local instance (priority := 2500) : NoMaxOrder Q :=
  ⟨fun a => ⟨a+1,lt_add_of_pos_right a ConstructiveRational.zero_lt_fraction_one⟩⟩
variable (em : ∀ P : Prop, P ∨ ¬P)
variable {I : Type} {s : I → Prop}

open PHI1Choice.FiniteGram PSDGram LinkParity NormalizedCompletion
open GeneralTreeGram BranchRestriction ProperTreeSymmetry TreeGramStabilizers
open UniformAlgebraicTrees FiniteOrthogonalCongruence
open TreeEquivariantExistence TreeExactGroupRealization
open ProperTreeCoordinates CanonicalAmbientAction ProjectiveGramClassification
open ConeAmbientClassification TreeRayPoints SourceCentering SourceConeMetric
open GeneralConeGram ConeAxis ConeGramClassification ConeFiniteGram
open CutCompactEmbedding TreeTopologicalEmbeddings
attribute [local instance 3000] branchGroup
variable {n d : ℕ} (hn : 2≤n) (G : Subgroup (P n))

def entries (n d : ℕ) : List (Keys n d) :=
  (List.finRange (ProperClusterIndex.size n)).flatMap fun i =>
    (List.finRange d).map fun j => (i,j)
theorem listed (i : Keys n d) : i∈entries n d :=
  List.mem_flatMap.mpr ⟨i.1,List.mem_finRange _,
    List.mem_map.mpr ⟨i.2,List.mem_finRange _,rfl⟩⟩

theorem projective_algebraic :
    ExactProjectiveRealization em hn G d ↔ Available G d := by
  rw [projective_system]
  constructor
  · rintro ⟨v,hv⟩
    obtain ⟨w,t,a⟩ := algebraic_solution em (entries n d) listed (valid_local em hn G)
      ⟨fun i => v i.1 i.2,hv⟩
    exact ⟨family w,fun i j => a (i,j),t⟩
  rintro ⟨v,_,t⟩
  exact ⟨v,t⟩

theorem cone_algebraic :
    ExactConeRealization em hn G d ↔ ConeAvailable hn G d := by
  constructor
  · rintro ⟨M,h,t⟩
    cases d with
    | zero => exact (no_zero_dimensional_group_cone em hn G ⟨M,h⟩).elim
    | succ k =>
      have p := (prescribed_group_dimension_shift em hn G M).mp h
      exact Quartic.push_cone ((projective_algebraic em hn G).mp ⟨M,p,t⟩) hn
  rintro ⟨v,_,t⟩
  exact (cone_system em hn G).mpr ⟨v,t⟩

def projectiveWitness (h : ExactProjectiveRealization em hn G d) :=
  chosen em G ((projective_algebraic em hn G).mp h)
def coneWitness (h : ExactConeRealization em hn G d) :=
  chosenCone em hn G ((cone_algebraic em hn G).mp h)

theorem projectiveWitness_spec (h : ExactProjectiveRealization em hn G d) :
    let f := projectiveWitness em hn G h
    All (All Algebraic) (rayImages em hn f) ∧
    PreservesFullCells f ∧ f (star em hn)=0 ∧
    IsCutEmbedding (TreeSourceCompactness.projectiveDistanceData n) CutEuclidean.distanceData f ∧
    ∀ σ : P n, σ∈G ↔ ∃ T : Coordinates d ≃ₗ[C] Coordinates d,
      PreservesPairing T ∧ ∀ x, T (f x)=f (NormalizedTreeSymmetry.projectiveRelabel σ x) :=
  chosen_spec em hn G ((projective_algebraic em hn G).mp h)

theorem coneWitness_spec (h : ExactConeRealization em hn G d) :
    let J := coneWitness em hn G h
    All Algebraic (rows em hn G ((cone_algebraic em hn G).mp h) 0) ∧
    All (All Algebraic) (coneRayImages em hn J) ∧
    PreservesFullConeCells J ∧ J (origin n)=0 ∧
    IsCutEmbedding (SourceEuclidean.treeDistanceData n) CutEuclidean.distanceData J ∧
    ∀ σ : P n, σ∈G ↔ ∃ T : Coordinates d ≃ₗ[C] Coordinates d,
      PreservesPairing T ∧ ∀ x, T (J x)=J (coneRelabel σ x) :=
  chosenCone_spec em hn G ((cone_algebraic em hn G).mp h)

end PHI1Paper.Specialize

