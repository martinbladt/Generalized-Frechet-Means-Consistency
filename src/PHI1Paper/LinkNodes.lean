module
public import PHI1Paper.LinkFan

@[expose] public section
namespace PHI1Paper.LinkParity
open PhiMeans.ChoiceFree PHI1ACFree CompactAnalysis
open PHI1Choice.FiniteGram PHI1Equivariance.PermutationRepresentation PSDGram
open ProperTreeCoordinates GeneralTreeGram SharpGramFactor FiniteOrthogonalCongruence
open MaskAlgebra ClusterHeights BranchRestriction
set_option autoImplicit false
local instance : IsOrderedRing CutReal := CutScalars.orderedRing
local notation "C" => CutReal
variable (em : ∀ P : Prop, P ∨ ¬P)

set_option maxRecDepth 4000
set_option maxHeartbeats 1200000
local instance decMask (n : ℕ) : DecidableEq (Mask n) := MaskPermutations.maskDecidableEq n

def node (i : V) : Mask 4 := match i.val with
  | 0 => (true,true,false,false,PUnit.unit)
  | 1 => (true,false,true,false,PUnit.unit)
  | 2 => (true,false,false,true,PUnit.unit)
  | 3 => (false,true,true,false,PUnit.unit)
  | 4 => (false,true,false,true,PUnit.unit)
  | 5 => (false,false,true,true,PUnit.unit)
  | 6 => (true,true,true,false,PUnit.unit)
  | 7 => (true,true,false,true,PUnit.unit)
  | _ => (true,false,true,true,PUnit.unit)

theorem node_proper : ∀ i, Proper (node i) := by decide
theorem node_inj : ∀ i j, node i = node j → i=j := by decide
theorem node_compat : ∀ i j, Edge i j → Compat (node i) (node j) := by
  unfold Compat ClusterHeights.Disjoint Member
  decide

def nodeIndex (i : V) := clusterIndex (node i) (node_proper i)
theorem index_node (i : V) : cluster (nodeIndex i) = node i := cluster_clusterIndex _ _
theorem drawing_four (v : Family 4 3) (h : NoCompatibleCollisions (gram v)) :
    Drawing (fun i => v (nodeIndex i)) := by
  apply produce v h
  · intro i j he
    apply node_inj
    rw [←index_node i,←index_node j,he]
  · intro i j e
    rw [index_node,index_node]
    exact node_compat i j e

end PHI1Paper.LinkParity
