module
public import PHI1Paper.PetersenCone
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

variable (em : ∀ P : Prop, P ∨ ¬P) {i j : V} {a b : C}
private local instance (priority := 2500) memD {n : ℕ} (i : Fin n) (A : Mask n) :
    Decidable (Member i A) := inferInstanceAs (Decidable (bit A i=true))

def qtr := natInverse 4
def tip := 5*qtr
theorem qtr4 : 4*qtr=1 := by
  have t := natInverse_cancel (by decide : 0<4)
  rw [Nat.cast_ofNat] at t; exact t
theorem tip4 : 4*tip=5 := by rw [tip,mul_left_comm,qtr4,mul_one]
theorem tip_pos : 0≤tip := mul_nonneg nn5 (natInverse_positive (by decide : 0<4)).le

theorem balanced_gauge (h : balanced i j) : gauge i j tip tip=5 := by
  rw [gauge,low,if_pos h,Nat.cast_ofNat,lesser_left le_rfl]
  exact Eq.trans (by ring : 5*(tip+tip)-6*tip=4*tip) tip4

def inside (i j : V) (r s : L) :=
  (Member r (label i) ∧ Member s (label i)) ∨ (Member r (label j) ∧ Member s (label j))
instance insideDec (i j : V) (r s : L) : Decidable (inside i j r s) := by
  unfold inside; infer_instance

theorem split_digits : ∀ i j r s, apart i j ∧ balanced i j ∧ r≠s →
    digits i.succ r s + digits j.succ r s = if inside i j r s then 6 else 12 := by decide
theorem split_diag : ∀ i j r, apart i j ∧ balanced i j → inside i j r r := by decide

def splitPoint (i j : V) : Matrix C 4 := affine em i j tip tip
theorem split_formula (i j : V) (r s : L) :
    4*splitPoint em i j r s=5*((mark em i.succ).val r s+(mark em j.succ).val r s)
      -6*(mark em 0).val r s := by
  unfold splitPoint affine
  calc
    _ = (4-4*tip-4*tip)*(mark em 0).val r s+
      (4*tip*(mark em i.succ).val r s+4*tip*(mark em j.succ).val r s) := by ring
    _ = _ := by rw [tip4]; ring

theorem cancel30_eq {x y : C} (h : 30*x=30*y) : x=y := by
  have u := natInverse_cancel (by decide : 0<30)
  rw [Nat.cast_ofNat] at u
  have p := congrArg (fun z : C => natInverse 30*z) h
  rw [←mul_assoc,←mul_assoc,mul_comm (natInverse 30),u,one_mul,one_mul] at p
  exact p

theorem split_distance (e : apart i j) (h : balanced i j) (r s : L) :
    splitPoint em i j r s=if inside i j r s then 0 else qtr := by
  by_cases ne : r=s
  · subst s; rw [splitPoint,affine_diag,if_pos (split_diag i j r ⟨e,h⟩)]
  apply cancel30_eq
  rw [splitPoint,scale30 em i j tip tip ne,←mul_add,←Nat.cast_add,split_digits i j r s ⟨e,h,ne⟩]
  by_cases b : inside i j r s
  · rw [if_pos b,if_pos b,Nat.cast_ofNat]
    calc
      _ = 5-4*tip := by ring
      _ = _ := by rw [tip4]; ring
  rw [if_neg b,if_neg b,Nat.cast_ofNat]
  calc
    _ = 5+2*tip := by ring
    _ = _ := by rw [←tip4]; unfold tip; ring

theorem balanced_vertex (e : apart i j) (h : balanced i j) :
    ∃ d : ProjectiveTree 4, d.val=splitPoint em i j ∧
      weight d i=tip ∧ weight d j=tip ∧ graphLink (chart d) := by
  obtain ⟨d,q,r,t,s⟩ := realize em e tip_pos tip_pos
    ((gauge_iff em e tip_pos tip_pos).mpr (balanced_gauge h).le)
  have p := (weight_cells em d).1
  refine ⟨d,q,r,t,flat_pos em p,i,j,e,warp_off em p s _ _,?_⟩
  rw [chart,flat_gauge p s e,r,t,balanced_gauge h]

end PHI1Paper.FourLink
