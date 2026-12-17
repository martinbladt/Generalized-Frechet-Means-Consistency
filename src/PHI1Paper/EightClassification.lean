module
public import PHI1Paper.EightNormalization
public import PHI1Paper.EightCollisions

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

open FiniteOrthogonalCongruence SourceMetric

def Congruent (f g : ProjectiveTree 4 → F) :=
  ∃ U : F ≃ F, Isometry U ∧ ∀ d, U (f d)=g d

include em in
theorem rigid {U : F → F} (h : Isometry U) (z : U 0=0) (p : U pole=pole)
    (a : U Shape.first=Shape.first) (r : U rotated=rotated) (x : F) : U x=x := by
  have move (v : F) (e : U v=v) : dot (U x-x) v=0 := by
    have d := h.pairing z x v
    rw [e] at d
    rw [dot_sub_left_pi,d,sub_self]
  exact sub_eq_zero.mp (perpendicular_zero em _ (move _ p) (move _ a) (move _ r))

include em in
theorem inequivalent {i j : Case} (c : Congruent (model i) (model j)) : i=j := by
  obtain ⟨U,h,u⟩ := c
  obtain ⟨a,b,e,f⟩ := frame_of_cycle em _ (CyclicEight.normalized em i)
  obtain ⟨l,m,r,s⟩ := frame_of_cycle em _ (CyclicEight.normalized em j)
  have fixed (k : M) (x : F) (y : model i (mark em k)=x) (w : model j (mark em k)=x) :
      U x=x := (congrArg U y.symm).trans ((u _).trans w)
  have idU := rigid em h (fixed _ _ a l) (fixed _ _ b m) (fixed _ _ e r) (fixed _ _ f s)
  exact distinct em (funext fun d => (idU _).symm.trans (u d))

include em in
theorem Ambient.model (i : Case) : Ambient (CyclicEight.model i) := by
  refine ⟨turn,isometry_of_dot turn_dot,turn_cube,⟨ex,?_⟩,fun d => ((CyclicEight.normalized em i).2.2.2 d).symm⟩
  intro e
  have m : sn*1-hlf*0=0 := congrFun e 1
  rw [mul_one,mul_zero,sub_zero] at m
  have ps : 0<sn := CutScalars.product_positive em _ _
    (root_positive pos3) (natInverse_positive (by decide : 0<2))
  exact ps.ne' m

include em in
theorem classification {f : ProjectiveTree 4 → F} (p : PreservesFullCells f) (s : Ambient f) :
    ∃! i, Congruent f (model i) := by
  obtain ⟨U,h,a⟩ := normal_form em p s
  obtain ⟨i,u⟩ := exhaustive em a (h.cells p)
  have t (d) : U (f d)=model i d := congrFun u d
  refine ⟨i,⟨U,h,t⟩,?_⟩
  rintro j ⟨V',b,v⟩
  apply inequivalent em
  refine ⟨V'.symm.trans U,?_,?_⟩
  · intro x y
    change CutEuclidean.distanceData.dist (U (V'.symm x)) (U (V'.symm y))=_
    rw [h,←b (V'.symm x) (V'.symm y),V'.apply_symm_apply,V'.apply_symm_apply]
  intro d
  change U (V'.symm (model j d))=model i d
  rw [←v,V'.symm_apply_apply,t]

theorem local_failure {f : ProjectiveTree 4 → F} (p : PreservesFullCells f) (s : Ambient f)
    {ε : C} (h : 0<ε) :
    ∃ x y : ProjectiveTree 4, x≠y ∧ f x=f y ∧
      distance (star em four).val x.val<ε ∧ distance (star em four).val y.val<ε := by
  obtain ⟨i,⟨U,_,k⟩,_⟩ := classification em p s
  obtain ⟨x,y,n,e,a,b⟩ := arbitrarily_close em (CyclicEight.normalized em i) (cells em i) h
  exact ⟨x,y,n,U.injective ((k x).trans (e.trans (k y).symm)),a,b⟩

include em in
theorem not_injective {f : ProjectiveTree 4 → F} (p : PreservesFullCells f) (s : Ambient f) :
    ¬Function.Injective f := by
  obtain ⟨x,y,n,e,_⟩ := local_failure em p s CutAtomCompletion.one_positive
  exact fun h => n (h e)

end PHI1Paper.CyclicEight
