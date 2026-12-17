module
public import PHI1Paper.LandmarkGroup
public import PHI1Paper.TreeTopologicalEmbeddings
@[expose] public section

namespace PHI1Paper.FourLink
open PhiMeans.ChoiceFree PHI1ACFree MaskAlgebra MaskPermutations ClusterHeights
open ProperTreeCoordinates TreeRayPoints TreeRayCoordinateBridge NormalizedCompletion SourceCentering
set_option autoImplicit false
set_option maxRecDepth 7000
set_option maxHeartbeats 3200000
local notation "C" => CutReal
local notation "L" => Fin 4
local notation "V" => Fin 10
local notation "Z" => Fin 5
local notation "W" => Fin 11

attribute [local instance 4000] smallAll smallSome
open PHI1Equivariance.PermutationRepresentation TreeHierarchyFaces TreeGramCollisionCriterion
open ProjectiveCoefficientRealization SourceMetric ProperTreeSymmetry
private local instance : IsOrderedRing C := CutScalars.orderedRing
local notation "four" => (by decide : 2≤4)
abbrev Id := Fin (ProperClusterIndex.size 4)
def edge (i : Fin 15) : V × V := match i.val with
  | 0 => (0,6)
  | 1 => (0,7)
  | 2 => (1,6)
  | 3 => (1,8)
  | 4 => (2,7)
  | 5 => (2,8)
  | 6 => (3,6)
  | 7 => (3,9)
  | 8 => (4,7)
  | 9 => (4,9)
  | 10 => (5,8)
  | 11 => (5,9)
  | 12 => (0,5)
  | 13 => (1,4)
  | _ => (2,3)


def balanced (i j : V) := cherry i ∧ cherry j
instance balancedDec (i j : V) : Decidable (balanced i j) := by unfold balanced;infer_instance
theorem edge_list : ∀ i j, i<j ∧ apart i j ↔ ∃ k, edge k=(i,j) := by decide
theorem edge_unique : ∀ i j, edge i=edge j → i=j := by decide
theorem edge_types : ∀ k, balanced (edge k).1 (edge k).2 ↔ 12≤k.val := by decide
theorem edge_neighbor : ∀ i, ∃ j, apart i j := by decide
theorem edge_closes : ∀ i j k, apart i j → (i=k ∨ apart i k) → (j=k ∨ apart j k) → k=i ∨ k=j := by decide

theorem maximal_pair (i j : V) (e : apart i j) (A : Mask 4) (p : Proper A)
    (u : Compat (label i) A) (v : Compat (label j) A) : A=label i ∨ A=label j := by
  obtain ⟨k,rfl,_⟩ := label_all A p
  by_cases a : k=i
  · exact .inl (congrArg label a)
  by_cases b : k=j
  · exact .inr (congrArg label b)
  exact (no_triangle i j k e ((petersen _ _).mpr ⟨Ne.symm a,u⟩)
    ((petersen _ _).mpr ⟨Ne.symm b,v⟩)).elim

def slot (i : V) : Id := clusterIndex (label i) (label_proper i)
theorem slot_label (i : V) : cluster (slot i)=label i := cluster_clusterIndex _ _
theorem slot_inj : Function.Injective slot := by
  intro i j e
  apply label_inj
  rw [←slot_label,←slot_label,e]
theorem slot_onto : Function.Surjective slot := by
  intro k
  obtain ⟨i,u⟩ := label_onto k
  exact ⟨i,cluster_injective ((slot_label i).trans u)⟩

def Supported (x : V → C) (i j : V) := ∀ k, k≠i → k≠j → x k=0
def weight (d : ProjectiveTree 4) (i : V) := coordinates d.val (slot i)
theorem cover_support (em : ∀ P : Prop, P ∨ ¬P) (x : V → C)
    (pairwise : ∀ a b, x a≠0 → x b≠0 → a≠b → apart a b) :
    ∃ i j, apart i j ∧ Supported x i j := by
  rcases em (∃ i, x i≠0) with ⟨i,p⟩|none
  · rcases em (∃ j, x j≠0 ∧ i≠j) with ⟨j,q,n⟩|one
    · have h := pairwise _ _ p q n
      refine ⟨i,j,h,?_⟩
      intro k a b
      rcases em (x k=0) with e|e
      · exact e
      exact (no_triangle i j k h (pairwise _ _ p e a.symm) (pairwise _ _ q e b.symm)).elim
    obtain ⟨j,h⟩ := edge_neighbor i
    refine ⟨i,j,h,?_⟩
    intro k a _
    exact (em (x k=0)).elim id (fun e => (one ⟨k,e,a.symm⟩).elim)
  obtain ⟨j,h⟩ := edge_neighbor 0
  exact ⟨0,j,h,fun k _ _ => (em (x k=0)).elim id (fun e => (none ⟨k,e⟩).elim)⟩

theorem weight_cells (em : ∀ P : Prop, P ∨ ¬P) (d : ProjectiveTree 4) :
    (∀ i, 0≤weight d i) ∧ ∃ i j, apart i j ∧ Supported (weight d) i j := by
  have t := coordinates_admissible em four d.val d.property.1
  refine ⟨fun i => t.1 _,cover_support em _ ?_⟩
  intro i j a b ne
  have e := t.2 (slot i) (slot j) a b
  rw [slot_label,slot_label] at e
  exact (petersen i j).mpr ⟨ne,e⟩

def both (i j : V) (a b : C) (k : Id) :=
  a*unitCoefficient (slot i) k+b*unitCoefficient (slot j) k

variable {i j : V} {a b : C}
theorem at_first (ne : i≠j) (a b : C) : both i j a b (slot i)=a := by
  rw [both,unitCoefficient,unitCoefficient,if_pos rfl,if_neg (slot_inj.ne ne),mul_one,mul_zero,add_zero]
theorem at_second (ne : i≠j) (a b : C) : both i j a b (slot j)=b := by
  rw [both,unitCoefficient,unitCoefficient,if_neg (slot_inj.ne ne.symm),if_pos rfl,mul_zero,mul_one,zero_add]
theorem elsewhere {k : V} (u : k≠i) (v : k≠j) (a b : C) : both i j a b (slot k)=0 := by
  rw [both,unitCoefficient,unitCoefficient,if_neg (slot_inj.ne u),if_neg (slot_inj.ne v),mul_zero,mul_zero,zero_add]

theorem supported_eq (ne : i≠j) (x : Id → C)
    (s : Supported (fun k => x (slot k)) i j) : x=both i j (x (slot i)) (x (slot j)) := by
  funext k
  obtain ⟨l,rfl⟩ := slot_onto k
  by_cases u : l=i
  · subst l;exact (at_first ne _ _).symm
  by_cases v : l=j
  · subst l;exact (at_second ne _ _).symm
  exact (s l u v).trans (elsewhere u v _ _).symm

theorem both_admissible (e : apart i j) (u : 0≤a) (v : 0≤b) :
    Admissible (n:=4) (both i j a b) := by
  obtain ⟨ne,c⟩ := (petersen _ _).mp e
  constructor
  · intro k
    exact add_nonneg (mul_nonneg u ((unit_admissible (n:=4) _).1 k))
      (mul_nonneg v ((unit_admissible (n:=4) _).1 k))
  have g (k : V) (p : both i j a b (slot k)≠0) : k=i ∨ k=j := by
    by_cases h : k=i
    · exact .inl h
    by_cases l : k=j
    · exact .inr l
    exact (p (elsewhere h l a b)).elim
  intro k l
  obtain ⟨r,rfl⟩ := slot_onto k
  obtain ⟨s,rfl⟩ := slot_onto l
  intro x y
  rw [slot_label,slot_label]
  rcases g r x with rfl|rfl <;> rcases g s y with rfl|rfl
  · exact .inr (.inl (below_refl _))
  · exact c
  · exact ProjectiveGramClassification.compat_reverse c
  exact .inr (.inl (below_refl _))

end PHI1Paper.FourLink
