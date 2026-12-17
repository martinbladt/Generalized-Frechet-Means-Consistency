module
public import PHI1Paper.LandmarkTable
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
open SourceMetric
variable (em : ∀ P : Prop, P ∨ ¬P)
local notation "four" => (by decide : 2≤4)
private local instance (priority := 2500) memD {n : ℕ} (i : Fin n) (A : Mask n) :
    Decidable (Member i A) := inferInstanceAs (Decidable (bit A i=true))

open ProperTreeSymmetry

def decodeLabel (A : Mask 4) : V :=
  match bit A 0,bit A 1,bit A 2,bit A 3 with
  | true,true,false,false => 0
  | true,false,true,false => 1
  | true,false,false,true => 2
  | false,true,true,false => 3
  | false,true,false,true => 4
  | false,false,true,true => 5
  | true,true,true,false => 6
  | true,true,false,true => 7
  | true,false,true,true => 8
  | false,true,true,true => 9

  | _,_,_,_ => 0
theorem decode_label : ∀ i, decodeLabel (label i)=i := by decide

theorem label_decode (A : Mask 4) (h : Proper A) : label (decodeLabel A)=A := by
  obtain ⟨i,rfl,_⟩ := label_all A h
  rw [decode_label]

def move (σ : Equiv.Perm L) (i : V) := decodeLabel (relabel σ (label i))
theorem move_spec (σ : Equiv.Perm L) (i : V) :
    label (move σ i)=relabel σ (label i) :=
  label_decode _ ((proper_relabel_iff σ _).mpr (label_proper i))

theorem move_inv (σ : Equiv.Perm L) (i : V) : move σ.symm (move σ i)=i := by
  apply label_inj
  rw [move_spec,move_spec,relabel_inverse]

def toMarks (σ : Equiv.Perm L) : Equiv.Perm W where
  toFun := Fin.cases 0 (fun i => (move σ i).succ)
  invFun := Fin.cases 0 (fun i => (move σ.symm i).succ)
  left_inv i := by
    cases i using Fin.cases with
    | zero => rfl
    | succ i => exact congrArg Fin.succ (move_inv σ i)
  right_inv i := by
    cases i using Fin.cases with
    | zero => rfl
    | succ i => exact congrArg Fin.succ (move_inv σ.symm i)

theorem toMarks_trans (σ τ : Equiv.Perm L) :
    toMarks (σ.trans τ)=(toMarks σ).trans (toMarks τ) := by
  apply Equiv.ext
  intro i
  cases i using Fin.cases with
  | zero => rfl
  | succ i =>
    change (move (σ.trans τ) i).succ=(move τ (move σ i)).succ
    apply congrArg Fin.succ
    apply label_inj
    rw [move_spec,move_spec,move_spec,relabel_composition]

theorem mark_move (σ : Equiv.Perm L) (i : W) :
    (mark em (toMarks σ i)).val=TreeClusterGeometry.relabel σ (mark em i).val := by
  cases i using Fin.cases with
  | zero =>
    change (star em four).val=TreeClusterGeometry.relabel σ (star em four).val
    rw [star_matrix]
    funext a b
    change (if a=b then (0:C) else _)=(if σ.symm a=σ.symm b then 0 else _)
    by_cases h : a=b
    · rw [if_pos h,if_pos (congrArg σ.symm h)]
    rw [if_neg h,if_neg (σ.symm.injective.ne h)]
  | succ i =>
    have e : clusterIndex (label (move σ i)) (label_proper _) =
        indexPermutation σ (clusterIndex (label i) (label_proper _)) := by
      apply cluster_injective
      rw [cluster_indexPermutation,cluster_clusterIndex,cluster_clusterIndex,move_spec]
    change (clusterPoint em four (clusterIndex (label (move σ i)) (label_proper _))).val=_
    rw [e,←relabel_clusterPoint]
    rfl

def MetricPerm (p : Equiv.Perm W) := ∀ i j, cost (p i) (p j)=cost i j
def LandmarkAut := {p : Equiv.Perm W // MetricPerm p}

theorem actual_isometry (p : Equiv.Perm W) : MetricPerm p ↔
    ∀ i j, distance (mark em (p i)).val (mark em (p j)).val =
        distance (mark em i).val (mark em j).val :=
  ⟨fun h i j => (cost_iff em _ _ _ _).mp (h i j),fun h i j => (cost_iff em _ _ _ _).mpr (h i j)⟩

theorem mark_injective : Function.Injective (mark em) := by
  intro i j e
  have t := (cost_iff em i j j j).mpr (by rw [e])
  exact (cost_zero i j).mp (t.trans ((cost_zero j j).mpr rfl))

include em in
theorem isometry_move (σ : Equiv.Perm L) : MetricPerm (toMarks σ) := by
  intro i j
  apply cast_nat_inj
  rw [←scaled_square em,←scaled_square em,mark_move,mark_move,squaredDistance_eq_native,
      squaredDistance_eq_native,TreeClusterGeometry.relabel_preserves_matrixSquaredDistance]

def triple (x : L) : W := ⟨10-x.val,by omega⟩
def missing (i : W) : L := ⟨(10-i.val)%4,by omega⟩

theorem triple_info : ∀ x, missing (triple x)=x ∧ cost 0 (triple x)=150 := by decide
theorem triple_range : ∀ i, cost 0 i=150 → triple (missing i)=i := by decide
theorem star_only : ∀ i j k, cost i j=30 ∧ cost i k=150 → i=0 := by decide
theorem triple_signature : ∀ i j, (∀ x, cost i (triple x)=cost j (triple x)) → i=j := by decide

def triNode (x : L) : V := ⟨9-x.val,by omega⟩
theorem tri_eq : ∀ x, (triNode x).succ=triple x := by decide
theorem tri_bits : ∀ x j, bit (label (triNode x)) j=true ↔ j≠x := by decide
theorem move_triple (σ : Equiv.Perm L) (x : L) : toMarks σ (triple x)=triple (σ x) := by
  rw [←tri_eq,←tri_eq]
  change (move σ (triNode x)).succ=(triNode (σ x)).succ
  apply congrArg Fin.succ
  apply label_inj
  rw [move_spec]
  apply ClusterHeights.mask_eq_of_members
  intro j
  obtain ⟨a,rfl⟩ := σ.surjective j
  unfold Member
  rw [bit_relabel_apply,tri_bits,tri_bits,σ.injective.ne_iff]

variable {p : Equiv.Perm W}
theorem MetricPerm.fixes (h : MetricPerm p) : p 0=0 :=
  star_only _ (p 1) (p 7) ⟨(h 0 1).trans rfl,(h 0 7).trans rfl⟩

theorem MetricPerm.back (h : MetricPerm p) : MetricPerm p.symm := by
  intro i j
  rw [←h,p.apply_symm_apply,p.apply_symm_apply]

theorem MetricPerm.node (h : MetricPerm p) (x : L) :
    triple (missing (p (triple x)))=p (triple x) :=
  triple_range _ (by rw [←h.fixes,h];exact (triple_info x).2)

def recoverFour (t : LandmarkAut) : Equiv.Perm L where
  toFun x := missing (t.val (triple x))
  invFun x := missing (t.val.symm (triple x))
  left_inv x := by
    dsimp only
    rw [t.property.node,t.val.symm_apply_apply]
    exact (triple_info x).1
  right_inv x := by
    dsimp only
    rw [t.property.back.node,t.val.apply_symm_apply]
    exact (triple_info x).1

include em in
theorem all_moves (t : LandmarkAut) : toMarks (recoverFour t)=t.val := by
  apply Equiv.ext
  intro i
  apply triple_signature
  intro x
  obtain ⟨y,rfl⟩ := (recoverFour t).surjective x
  have a : triple (recoverFour t y)=t.val (triple y) := t.property.node y
  exact (congrArg (cost _) (move_triple (recoverFour t) y).symm).trans
    ((isometry_move em _ _ _).trans (by rw [a,t.property]))

def metric_iso : Equiv.Perm L ≃ LandmarkAut where
  toFun σ := ⟨toMarks σ,isometry_move em σ⟩
  invFun := recoverFour
  left_inv σ := by
    apply Equiv.ext
    intro x
    change missing (toMarks σ (triple x))=σ x
    rw [move_triple]
    exact (triple_info (σ x)).1
  right_inv t := Subtype.ext (all_moves em t)

def metric_24 : Fin 24 ≃ LandmarkAut := (enumerate 4).trans (metric_iso em)

end PHI1Paper.FourLink
