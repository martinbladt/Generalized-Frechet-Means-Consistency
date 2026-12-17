module
public import PHI1Paper.Subdivision
public import PHI1Paper.ConeAmbientClassification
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
local notation "F" => (Fin 3 → CutReal)
local notation "four" => (by decide : 2≤4)
private local instance : IsOrderedRing C := CutScalars.orderedRing
variable (em : ∀ P : Prop, P ∨ ¬P)

theorem pos6 : 0<(6:C) := by
  have p := CutAtomCompletion.one_positive
  exact (add_pos (add_pos p p) (add_pos (add_pos p p) (add_pos p p))).trans_eq (by ring)
theorem pos3 : 0<(3:C) := by
  have p := CutAtomCompletion.one_positive
  exact (add_pos p (add_pos p p)).trans_eq (by ring)
def six := BracketedReal.cutSqrt 6 pos6.le
def three := BracketedReal.cutSqrt 3 pos3.le
theorem root_positive {s : C} (p : 0<s) : 0<BracketedReal.cutSqrt s p.le := by
  apply lt_of_le_of_ne (BracketedReal.cutSqrt_nonnegative _)
  intro h
  have z := BracketedReal.cutSqrt_mul_self p.le
  rw [←h,zero_mul] at z
  exact p.ne z

def pole : F := ![0,0,six*natInverse 6]
def first : F := ![six*natInverse 15,0,six*natInverse 30]
def rotated : F := ![-(six*natInverse 30),three*(six*natInverse 30),six*natInverse 30]

/-- The common data of the normalized solutions, with no equations imposed
on the remaining orbits. The landmark order is that of the eleven-point table. -/
def Frame (f : ProjectiveTree 4 → F) :=
  f (mark em 0)=0 ∧ f (mark em 7)=pole ∧ f (mark em 1)=first ∧ f (mark em 4)=rotated

include em in
theorem cancel_pos {x y : C} (p : 0<y) (q : x*y=0) : x=0 := by
  rcases NativeClusterCoefficients.total em 0 x with h|h
  · rcases em (x=0) with z|z
    · exact z
    exact False.elim ((CutScalars.product_positive em x y (lt_of_le_of_ne h (Ne.symm z)) p).ne' q)
  rcases em (x=0) with z|z
  · exact z
  have g := neg_pos.mpr (lt_of_le_of_ne h z)
  exact False.elim ((CutScalars.product_positive em _ _ g p).ne' (by exact (show -x*y= -(x*y) by ring).trans (by rw [q,neg_zero])))

theorem dot3 (c x : F) : dot c x=c 0*x 0+(c 1*x 1+(c 2*x 2+0)) := rfl
include em in
theorem perpendicular_zero (c : F) (p : dot c pole=0) (a : dot c first=0)
    (b : dot c rotated=0) : c=0 := by
  have s : 0<six := root_positive pos6
  have t : 0<three := root_positive pos3
  have h (k : ℕ) (u : 0<k) := CutScalars.product_positive em _ _ s (natInverse_positive u)
  have z : c 2=0 := by
    apply cancel_pos em (h 6 (by decide))
    change c 0*0+(c 1*0+(c 2*(six*natInverse 6)+0))=0 at p
    simp only [mul_zero,zero_add,add_zero] at p
    exact p
  have x : c 0=0 := by
    apply cancel_pos em (h 15 (by decide))
    change c 0*(six*natInverse 15)+(c 1*0+(c 2*(six*natInverse 30)+0))=0 at a
    simp only [z,mul_zero,zero_mul,add_zero] at a
    exact a
  have y : c 1=0 := by
    apply cancel_pos em (CutScalars.product_positive em _ _ t (h 30 (by decide)))
    rw [dot3,x,z,zero_mul,zero_mul,add_zero,add_zero,zero_add] at b
    exact b
  funext i
  have r : i=0 ∨ i=1 ∨ i=2 := by omega
  rcases r with rfl|rfl|rfl
  · exact x
  · exact y
  exact z

theorem no_axis (f : ProjectiveTree 4 → F) (h : Frame em f) (c : F) :
    ¬AxisConditions four c (rayImages em four f) := by
  rintro ⟨n,g⟩
  obtain ⟨_,q,a,b⟩ := h
  have z := perpendicular_zero em c
    (by rw [←q];exact g (slot 6)) (by rw [←a];exact g (slot 0)) (by rw [←b];exact g (slot 3))
  rw [z,dot3] at n
  change (0:C)*0+(0*0+(0*0+0))=natInverse (Nat.choose 4 2) at n
  simp only [zero_mul,zero_add] at n
  exact (natInverse_positive (Nat.choose_pos four)).ne n

/-- There is no full cone extension in the same ambient space even after
a translation on the slice. The apex can start at any target point. -/
theorem no_three_lift (f : ProjectiveTree 4 → F) (h : Frame em f)
    (J : ConeTree 4 → F) (p : PreservesFullConeCells J)
    (e : centeredSlice em four J=f) : False := by
  let K : ConeTree 4 → F := fun x => J x-J (origin 4)
  have a : PreservesFullConeCells K := by
    intro k g t x y u v
    exact (distance_sub_same _ _ _).trans (p g t x y u v)
  have z : K (origin 4)=0 := sub_self _
  have eq : centeredSlice em four K=f := by
    rw [←e];funext d
    unfold centeredSlice K
    exact sub_sub_sub_cancel_right _ _ _
  have g := cone_map_axis_conditions em four K a z
  rw [coneRayImages,eq] at g
  exact no_axis em f h _ g

end PHI1Paper.Shape
