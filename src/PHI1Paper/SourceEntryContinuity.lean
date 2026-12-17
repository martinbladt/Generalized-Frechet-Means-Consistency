module

public import PHI1Paper.FiniteCutContinuity
public import PHI1ACFree.SourceEuclidean

@[expose] public section

/-! Every entry of an actual symmetric zero-diagonal source matrix is
one-Lipschitz for the upper-triangle Euclidean chord metric. -/
namespace PHI1Paper.SourceEntryContinuity

open PhiMeans.ChoiceFree BracketedReal CutEuclidean PHI1ACFree
open SourceMetric SourceConeMetric SourceEuclidean PHI1ACFree.CompactAnalysis
open FiniteCoordinateCompactness FiniteCutContinuity
local notation "C" => CutReal

/-- The entry estimate for actual ultrametric matrices. -/
theorem entry_difference_le_distance {n : ℕ} (x y : ConeTree n) (i j : Fin n) :
    cutAbs (x.val i j-y.val i j) ≤ (treeDistanceData n).dist x y := by
  have hup (i j : Fin n) (hij : i<j) :
      cutAbs (x.val i j-y.val i j) ≤ (treeDistanceData n).dist x y := by
    obtain ⟨k,hk⟩ := List.mem_iff_get.mp (upperPairs_contains i j hij)
    have hh := cutAbs_coordinate_le_norm (upperCoordinates x.val-upperCoordinates y.val) k
    change cutAbs (x.val ((upperPairs n).get k).1 ((upperPairs n).get k).2-
      y.val ((upperPairs n).get k).1 ((upperPairs n).get k).2) ≤ _ at hh
    rw [hk] at hh
    change cutAbs (x.val i j-y.val i j) ≤ SourceMetric.distance x.val y.val
    rw [distance_eq_upperCoordinates x.val y.val x.property.1 y.property.1
      x.property.2.1 y.property.2.1]
    exact hh
  rcases lt_trichotomy i j with hij | hij | hij
  · exact hup i j hij
  · subst j
    rw [x.property.1 i,y.property.1 i,sub_self]
    have hz : cutAbs (0 : C)=0 := (cutAbs_eq_zero_iff (0 : C)).mpr rfl
    rw [hz]
    exact (treeDistanceData n).nonnegative x y
  · rw [x.property.2.1 i j,y.property.2.1 i j]
    exact hup j i hij

theorem entry_scalarModulus {n : ℕ} (i j : Fin n) :
    ScalarModulus (treeDistanceData n) (fun x : ConeTree n => x.val i j) := by
  intro ε hε
  exact ⟨ε,hε,fun x _ y _ hxy => (entry_difference_le_distance x y i j).trans hxy⟩

end PHI1Paper.SourceEntryContinuity
