module
public import PHI1Paper.ThreeLine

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

open ProperTreeSymmetry MaskPermutations FinitePartialPermutation
local instance maskKlein (m : ℕ) : DecidableEq (Mask m) := MaskPermutations.maskDecidableEq m
set_option maxRecDepth 4000
set_option maxHeartbeats 1200000

def p (i : Fin 3) : V := ⟨i.val, by omega⟩
def q (i : Fin 3) : V := ⟨5-i.val, by omega⟩
def left (i : Fin 3) := nodeIndex (p i)
def right (i : Fin 3) := nodeIndex (q i)

def double (i : Fin 3) : P 4 :=
  match i.val with
  | 0 => (swap 0 1).trans (swap 2 3)
  | 1 => (swap 0 2).trans (swap 1 3)
  | _ => (swap 0 3).trans (swap 1 2)

theorem fixed_left (i : Fin 3) : indexPermutation (double i) (left i)=left i := by
  apply cluster_injective
  rw [cluster_indexPermutation,left,index_node]
  exact (by decide : ∀ j : Fin 3, relabel (double j) (node (p j))=node (p j)) i

theorem fixed_right (i : Fin 3) : indexPermutation (double i) (right i)=right i := by
  apply cluster_injective
  rw [cluster_indexPermutation,right,index_node]
  exact (by decide : ∀ j : Fin 3, relabel (double j) (node (q j))=node (q j)) i

theorem flip_left {i j : Fin 3} (ne : i≠j) : indexPermutation (double i) (left j)=right j := by
  apply cluster_injective
  rw [cluster_indexPermutation,left,right,index_node,index_node]
  exact (by decide : ∀ a b : Fin 3, a≠b → relabel (double a) (node (p b))=node (q b)) i j ne

theorem flip_right {i j : Fin 3} (ne : i≠j) : indexPermutation (double i) (right j)=left j := by
  apply cluster_injective
  rw [cluster_indexPermutation,left,right,index_node,index_node]
  exact (by decide : ∀ a b : Fin 3, a≠b → relabel (double a) (node (q b))=node (p b)) i j ne

theorem diff_index {a b : V} (d : a≠b) : nodeIndex a ≠ nodeIndex b := by
  intro e
  exact d (node_inj a b (by rw [←index_node,←index_node,e]))

theorem lr (i j : Fin 3) : left i≠right j :=
  diff_index ((by decide : ∀ a b : Fin 3, p a≠q b) i j)
theorem ll {i j : Fin 3} (e : i≠j) : left i≠left j :=
  diff_index ((by decide : ∀ a b : Fin 3, a≠b → p a≠p b) i j e)
theorem adjacent (i : Fin 3) : Compat (cluster (left i)) (cluster (right i)) := by
  rw [left,right,index_node,index_node]
  exact node_compat _ _ ((by decide : ∀ a, Edge (p a) (q a)) i)

variable {d : ℕ} (v : Family 4 d)
def total (i : Fin 3) := v (left i)+v (right i)
def dif (i : Fin 3) := v (left i)-v (right i)

theorem total_scale (x : C) (i : Fin 3) :
    x • total v i = x • v (left i)+x • v (right i) := by
  funext l;exact mul_add _ _ _

theorem total_nz (h : NoCompatibleCollisions (gram v)) (i : Fin 3) : total v i ≠ 0 := by
  intro e
  apply no_vanish h (lr i i) (adjacent i) CutAtomCompletion.one_positive CutAtomCompletion.one_positive.le
  rw [←total_scale,e]
  funext l;exact mul_zero _

theorem total_separated (h : NoCompatibleCollisions (gram v)) (i j : Fin 3) (ne : i≠j)
    (x y : C) (hx : 0<x) (hy : 0<y) : x • total v i ≠ y • total v j := by
  intro e
  rw [total_scale,total_scale] at e
  have u := congrFun (nc_eq h (pair_adm (adjacent i) hx.le hx.le)
    (pair_adm (adjacent j) hy.le hy.le) (by rw [pair_sum,pair_sum,e])) (left i)
  rw [pair_first (lr i i),pair_other (ll ne) (lr i j)] at u
  exact hx.ne' u

theorem dif_nz (h : NoCompatibleCollisions (gram v)) (i : Fin 3) : dif v i ≠ 0 := by
  intro e
  have he : v (left i)=v (right i) := sub_eq_zero.mp e
  apply pos_distinct h (lr i i) CutAtomCompletion.one_positive CutAtomCompletion.one_positive
  rw [he]

end PHI1Paper.LinkParity
