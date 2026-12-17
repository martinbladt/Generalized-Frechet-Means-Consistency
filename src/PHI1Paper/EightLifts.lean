module
public import PHI1Paper.EightClassification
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


open GeneralConeGram ConeAxis ConeGramClassification SourceConeMetric
open ConeAmbientClassification ProperTreeSymmetry PHI1Equivariance.PermutationAction

include em in
/-- The extension is impossible even if the whole slice has been moved
by an arbitrary Euclidean isometry. The apex position is unrestricted. -/
theorem impossible {f : ProjectiveTree 4 → F} (p : PreservesFullCells f) (s : Ambient f) :
    ¬∃ J : ConeTree 4 → F, PreservesFullConeCells J ∧
        ∀ x, J (includeProjective x)=f x := by
  rintro ⟨J,c,e⟩
  obtain ⟨U,h,u⟩ := normal_form em p s
  apply (cyclic_apex em _ u (h.cells p)).1
  refine ⟨fun d => U (J d),?_,?_⟩
  · intro k T t x y a b
    exact (h _ _).trans (c T t x y a b)
  funext x
  change U (J (includeProjective x))-U (J (includeProjective (star em four)))=U (f x)
  rw [e,e,show U (f (star em four))=0 from u.1,sub_zero]

theorem retained {f : ProjectiveTree 4 → F} (p : PreservesFullCells f) (s : Ambient f)
    {Y : Type} (J : ConeTree 4 → Y) (j : F → Y) (h : ∀ x, J (includeProjective x)=j (f x))
    {ε : C} (b : 0<ε) :
    ∃ x y : ConeTree 4, x≠y ∧ J x=J y ∧
      distance (star em four).val x.val<ε ∧ distance (star em four).val y.val<ε := by
  obtain ⟨x,y,n,e,l,r⟩ := local_failure em p s b
  refine ⟨includeProjective x,includeProjective y,?_,?_,l,r⟩
  · exact fun g => n (Subtype.ext (congrArg (fun w : ConeTree 4 => w.val) g))
  rw [h,h,e]

theorem lifts (i : Case) :
    (¬∃ J : ConeTree 4 → F, PreservesFullConeCells J ∧
        ∀ x, J (includeProjective x)=model i x) ∧
    ∃ J : ConeTree 4 → Fin 4 → C, PreservesFullConeCells J ∧ J (origin 4)=0 ∧
      (∀ d, J (includeProjective d)=Fin.cases (radialScale four) (model i d)) ∧
      (∀ d, J (coneRelabel cycle d)=up (J d)) ∧ ¬Function.Injective J ∧
      ∀ ε : C, 0<ε → ∃ x y : ConeTree 4, x≠y ∧ J x=J y ∧
        distance (star em four).val x.val<ε ∧ distance (star em four).val y.val<ε := by
  have p : PreservesFullCells (model i) := cells em i
  have s := Ambient.model em i
  obtain ⟨J,c,z,e,u,b⟩ := four_lift em _ (normalized em i) p
  exact ⟨impossible em p s,J,c,z,e,u,fun h => not_injective em p s (b.mp h),
    fun _ h => retained em p s J (fun v => Fin.cases (radialScale four) v) e h⟩

end PHI1Paper.CyclicEight
