module
public import PHI1Paper.EightOrientation

@[expose] public section
namespace PHI1Paper.CyclicEight
open PhiMeans.ChoiceFree PHI1ACFree
open PHI1Choice.FiniteGram PSDGram SourceCentering NormalizedCompletion
open ProperTreeCoordinates TreeRayPoints GeneralTreeGram ProjectiveGramClassification
open FourLink Shape MaskAlgebra ClusterHeights
set_option autoImplicit false
set_option maxHeartbeats 4200000
set_option maxRecDepth 9000
private local instance : IsOrderedRing CutReal := CutScalars.orderedRing
local notation "C" => CutReal
local notation "F" => (Fin 3 → CutReal)
local notation "four" => (by decide : 2≤4)
local notation "V" => Fin 10
local notation "M" => Fin 11
attribute [local instance 4000] smallAll smallSome
variable (em : ∀ P : Prop, P ∨ ¬P)

open FiniteOrthogonalCongruence ProjectiveAmbientClassification TreeAmbientNormalization ConeAxis

def Isometry (T : F → F) := ∀ x y, CutEuclidean.distanceData.dist (T x) (T y)=
  CutEuclidean.distanceData.dist x y

theorem Isometry.pairing {T : F → F} (h : Isometry T) (z : T 0=0) (x y : F) :
    dot (T x) (T y)=dot x y :=
  dot_eq_of_three_distances _ _ _ _ (by simpa only [z] using h x 0)
    (by simpa only [z] using h y 0) (h _ _)

theorem isometry_of_dot {T : F → F} (h : ∀ x y, dot (T x) (T y)=dot x y) : Isometry T := by
  intro x y
  have v : CutEuclidean.distanceData.dist (T x) (T y)*CutEuclidean.distanceData.dist (T x) (T y)=
      CutEuclidean.distanceData.dist x y*CutEuclidean.distanceData.dist x y := by
    rw [distance_squared_recursive,distance_squared_recursive,dot_sub_self,dot_sub_self,h,h,h,h]
  exact le_antisymm
    (BracketedReal.le_of_cutMul_self_le_cutMul_self (CutEuclidean.distanceData.nonnegative _ _) v.le)
    (BracketedReal.le_of_cutMul_self_le_cutMul_self (CutEuclidean.distanceData.nonnegative _ _) v.ge)

theorem Isometry.cells {T : F → F} (h : Isometry T) {f : ProjectiveTree 4 → F}
    (p : PreservesFullCells f) : PreservesFullCells (fun d => T (f d)) :=
  fun F' g x y a b => (h _ _).trans (p F' g x y a b)

def anchor : Fin 2 → V := ![6,0]

theorem anchors : ∀ i j, Compat (label (anchor i)) (label (anchor j)) := by
  unfold Compat ClusterHeights.Disjoint Member
  decide +kernel

theorem anchor_pairs {f : ProjectiveTree 4 → F} (h : PreservesFullCells f)
    (a : f (mark em 0)=0) (i j : Fin 2) :
    dot (f (mark em (anchor i).succ)) (f (mark em (anchor j).succ))=
      completion (label (anchor i)) (label (anchor j)) := by
  have e := ray_gram_compatible em four f h a (slot (anchor i)) (slot (anchor j))
  rw [slot_label,slot_label] at e
  exact e (anchors _ _)

def shift (v : F) : F ≃ F where
  toFun x := x-v
  invFun x := x+v
  left_inv x := sub_add_cancel x v
  right_inv x := add_sub_cancel_right x v

theorem placed {f : ProjectiveTree 4 → F} (h : PreservesFullCells f) :
    ∃ U : F ≃ F, Isometry U ∧ U (f (mark em 0))=0 ∧ U (f (mark em 7))=pole ∧
      U (f (mark em 1))=Shape.first := by
  let g := projectiveCentered em four f
  let a := fun i => g (mark em (anchor i).succ)
  let b := fun i => model 0 (mark em (anchor i).succ)
  have e (i j : Fin 2) : gram a i j=gram b i j :=
    (anchor_pairs em (f:=g) (projectiveCentered_full_cells em four _ h) (projectiveCentered_star em four f)
      i j).trans (anchor_pairs em (f:=model 0) (cells em 0) (CyclicEight.normalized em 0).1 i j).symm
  obtain ⟨U,p,q,_⟩ := exists_orthogonal_congruence em a b e
  let T := (shift (f (mark em 0))).trans U.toEquiv
  refine ⟨T,fun x y => (preservesPairing_distance U p _ _).trans
    (distance_sub_same x y (f (mark em 0))),?_,?_,?_⟩
  · change U (f (mark em 0)-f (mark em 0))=0
    rw [sub_self]
    exact U.map_zero
  · exact (q 0).trans (CyclicEight.normalized em 0).2.1
  exact (q 1).trans (CyclicEight.normalized em 0).2.2.1

def generator (d : ProjectiveTree 4) := NormalizedTreeSymmetry.projectiveRelabel cycle d

/-- An arbitrary nontrivial Euclidean isometric action of the cyclic group
of order three intertwining the specified leaf cycle. -/
def Ambient (f : ProjectiveTree 4 → F) :=
  ∃ R : F → F, Isometry R ∧ (∀ x, R (R (R x))=x) ∧ (∃ x, R x≠x) ∧
    ∀ d, R (f d)=f (generator d)

theorem fix_mark {i : M} (h : toMarks cycle i=i) : generator (mark em i)=mark em i :=
  Subtype.ext (by have a := mark_move em cycle i;rw [h] at a;exact a.symm)

theorem normal_form {f : ProjectiveTree 4 → F} (p : PreservesFullCells f) (s : Ambient f) :
    ∃ U : F ≃ F, Isometry U ∧ CyclicData em (fun d => U (f d)) := by
  obtain ⟨U,iso,z,q,a⟩ := placed em p
  obtain ⟨R,i,c,⟨x,n⟩,m⟩ := s
  let T := fun w => U (R (U.symm w))
  have act (d) : T (U (f d))=U (f (generator d)) := by
    unfold T
    rw [U.symm_apply_apply,m]
  have axis : Axis T := by
    have e : Isometry T := by
      intro u v
      unfold T
      rw [iso,i,←iso (U.symm u) (U.symm v),U.apply_symm_apply,U.apply_symm_apply]
    have r := act (mark em 0)
    rw [fix_mark em (by decide : toMarks cycle 0=0),z] at r
    refine ⟨e.pairing r,?_,⟨U x,?_⟩,?_⟩
    · intro w
      unfold T
      rw [U.symm_apply_apply,U.symm_apply_apply,c,U.apply_symm_apply]
    · unfold T
      rw [U.symm_apply_apply]
      exact fun t => n (U.injective t)
    have l := act (mark em 7)
    rwa [fix_mark em (by decide : toMarks cycle 7=7),q] at l
  obtain ⟨b,hb⟩ := orient em axis
  let E : F ≃ F := ⟨align b,align b,align_twice b,align_twice b⟩
  refine ⟨U.trans E,fun y w => (isometry_of_dot (align_dot b) _ _).trans (iso y w),?_,?_,?_,?_⟩
  · exact (congrArg (align b) z).trans (align_fixed b 0 rfl)
  · exact (congrArg (align b) q).trans (align_fixed b pole rfl)
  · exact (congrArg (align b) a).trans (align_fixed b Shape.first rfl)
  intro d
  exact (congrArg (align b) (act d).symm).trans (hb _)

end PHI1Paper.CyclicEight
