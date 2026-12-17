module
public import PHI1Paper.CyclicTurn
@[expose] public section
namespace PHI1Paper.Shape
open PhiMeans.ChoiceFree PHI1ACFree
open PHI1Choice.FiniteGram PHI1ACFree.PSDGram
open SourceCentering NormalizedCompletion SourceConeMetric
open ProperTreeCoordinates TreeRayPoints GeneralTreeGram ProjectiveGramClassification
open GeneralConeGram ConeAxis ConeGramClassification FourLink
set_option autoImplicit false
set_option maxHeartbeats 2000000
set_option maxRecDepth 5000
local notation "C" => CutReal
local notation "F" => Fin 3 → CutReal
local notation "four" => (by decide : 2≤4)
private local instance : IsOrderedRing C := CutScalars.orderedRing
variable (em : ∀ P : Prop, P ∨ ¬P)

open ConeAmbientClassification ProperTreeSymmetry PHI1Equivariance.PermutationAction

def up (x : Fin 4 → C) : Fin 4 → C := Fin.cases (x 0) (turn (fun i => x i.succ))
theorem up_dot (x y : Fin 4 → C) : dot (up x) (up y)=dot x y :=
  congrArg (x 0*y 0+·) (turn_dot (fun i => x i.succ) (fun i => y i.succ))

theorem up_cube (x : Fin 4 → C) : up (up (up x))=x := by
  funext i
  cases i using Fin.cases with
  | zero => rfl
  | succ i => exact congrFun (turn_cube (fun j => x j.succ)) i

def CyclicData (f : ProjectiveTree 4 → F) :=
  f (mark em 0)=0 ∧ f (mark em 7)=pole ∧ f (mark em 1)=first ∧
  ∀ d, f (NormalizedTreeSymmetry.projectiveRelabel cycle d)=turn (f d)

theorem frame_of_cycle (f : ProjectiveTree 4 → F) (h : CyclicData em f) : Frame em f := by
  obtain ⟨a,b,c,w⟩ := h
  refine ⟨a,b,c,?_⟩
  have t : mark em 4=NormalizedTreeSymmetry.projectiveRelabel cycle (mark em 1) :=
    Subtype.ext (by have q := mark_move em cycle 1;rw [move12] at q;exact q)
  rw [t,w,c,turn_first]

theorem four_lift (f : ProjectiveTree 4 → F) (h : CyclicData em f) (p : PreservesFullCells f) :
    ∃ J : ConeTree 4 → Fin 4 → C, PreservesFullConeCells J ∧ J (origin 4)=0 ∧
      (∀ d, J (includeProjective d)=Fin.cases (radialScale four) (f d)) ∧
      (∀ d, J (coneRelabel cycle d)=up (J d)) ∧ (Function.Injective J ↔ Function.Injective f) := by
  let v := rayImages em four f
  have s : f (star em four)=0 := h.1
  have t := ray_gram_compatible em four f p s
  have q := full_cell_map_reconstruction em four f p s
  refine ⟨GeneralConeGram.coneMap four v,
    coneMap_preserves_full_cells em four (gram v) t v (fun _ _ => rfl),
    coneMap_origin em four v,?_,?_,?_⟩
  · intro d
    rw [coneMap_on_projective,←q]
  · intro d
    have u : (fun i => v (indexPermutation cycle i))=(fun i => turn (v i)) := by
      funext i
      change f (clusterPoint em four (indexPermutation cycle i))=turn (f (clusterPoint em four i))
      rw [←relabel_clusterPoint em four,h.2.2.2]
    unfold GeneralConeGram.coneMap GeneralConeGram.coneCoordinates
    rw [cone_mass_relabel,cone_coordinates_relabel em four,combine_permute,u,←turn_combine]
    rfl
  rw [coneMap_injective_iff_projective em four (gram v) v (fun _ _ => rfl),←q]

/-- Common to every normalized solution of the cyclic projective problem,
independently of the number or coordinates of the remaining orbits. -/
theorem cyclic_apex (f : ProjectiveTree 4 → F) (h : CyclicData em f) (p : PreservesFullCells f) :
    (¬∃ J : ConeTree 4 → F, PreservesFullConeCells J ∧ centeredSlice em four J=f) ∧
    (∃ J : ConeTree 4 → Fin 4 → C, PreservesFullConeCells J ∧ J (origin 4)=0 ∧
      (∀ d, J (includeProjective d)=Fin.cases (radialScale four) (f d)) ∧
      (∀ d, J (coneRelabel cycle d)=up (J d)) ∧ (Function.Injective J ↔ Function.Injective f)) := by
  refine ⟨?_,four_lift em f h p⟩
  rintro ⟨J,q,e⟩
  exact no_three_lift em f (frame_of_cycle em f h) J q e

end PHI1Paper.Shape
