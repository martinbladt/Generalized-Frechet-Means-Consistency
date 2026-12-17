module
public import PHI1Paper.FourAffine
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

def lesser (a b : C) := -((-a) ⊔ (-b))
theorem lesser_left (h : a≤b) : lesser a b=a := by
  rw [lesser,sup_eq_left.mpr (neg_le_neg h),neg_neg]
theorem lesser_right (h : b≤a) : lesser a b=b := by
  rw [lesser,sup_eq_right.mpr (neg_le_neg h),neg_neg]

def low (i j : V) : ℕ := if balanced i j then 6 else 0
theorem low_symm : ∀ i j, low i j=low j i := by decide
theorem low_bound : ∀ i j r s, apart i j ∧ r≠s →
    low i j ≤ digits i.succ r s + digits j.succ r s := by decide
theorem tight : ∀ i j, apart i j → ∃ r s, r≠s ∧ digits i.succ r s=0 ∧
    digits j.succ r s=low i j := by decide

def gauge (i j : V) (a b : C) := 5*(a+b)-(low i j:C)*lesser a b
theorem scale30 (i j : V) (a b : C) {r s : L} (ne : r≠s) :
    30*affine em i j a b r s=5*(1-a-b)+
      (a*(digits i.succ r s:C)+b*(digits j.succ r s:C)) := by
  have f := digits_spec em 0 r s
  rw [show digits 0 r s=5 by rw [digits,if_neg ne]; rfl] at f
  norm_num only [Nat.cast_ofNat] at f
  unfold affine
  rw [mul_add,mul_add,mul_left_comm (30:C) (1-a-b),mul_left_comm (30:C) a,
    mul_left_comm (30:C) b,f,digits_spec em,digits_spec em,mul_comm (1-a-b)]

theorem cast_mono {n m : ℕ} (h : n≤m) : (n:C)≤(m:C) := by
  obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le h
  rw [Nat.cast_add]
  exact le_add_of_nonneg_right (nat_cut_nonnegative _)

theorem nc30 : 0≤(30:C) := by
  have h := nat_cut_nonnegative 30
  rw [Nat.cast_ofNat] at h
  exact h

theorem unscale30 {x : C} (h : 0≤30*x) : 0≤x := by
  have q := mul_nonneg (natInverse_positive (by decide : 0<30)).le h
  have z := natInverse_cancel (by decide : 0<30)
  norm_num only [Nat.cast_ofNat] at z
  rw [←mul_assoc,mul_comm (natInverse 30),z,one_mul] at q
  exact q

theorem gauge_iff (e : apart i j) (pa : 0≤a) (pb : 0≤b) :
    (∀ r s, 0≤affine em i j a b r s) ↔ gauge i j a b≤5 := by
  constructor
  · intro p
    apply sub_nonneg.mp
    rcases NativeClusterCoefficients.total em a b with h|h
    · obtain ⟨r,s,ne,v,u⟩ := tight j i ((apart_symm i j).mp e)
      have q := mul_nonneg nc30 (p r s)
      rw [scale30 em i j a b ne,v,u,low_symm j,Nat.cast_zero] at q
      rw [gauge,lesser_left h]
      exact le_trans q (le_of_eq (by ring))
    obtain ⟨r,s,ne,u,v⟩ := tight i j e
    have q := mul_nonneg nc30 (p r s)
    rw [scale30 em i j a b ne,v,u,Nat.cast_zero] at q
    rw [gauge,lesser_right h]
    exact le_trans q (le_of_eq (by ring))
  intro bound r s
  by_cases ne : r=s
  · subst s; exact (affine_diag em i j a b r).symm.le
  apply unscale30
  rw [scale30 em i j a b ne]
  have h := cast_mono (low_bound i j r s ⟨e,ne⟩)
  rw [Nat.cast_add] at h
  have t : 0≤lesser a b ∧ lesser a b≤a ∧ lesser a b≤b := by
    rcases NativeClusterCoefficients.total em a b with q|q
    · rw [lesser_left q]; exact ⟨pa,le_rfl,q⟩
    rw [lesser_right q]; exact ⟨pb,q,le_rfl⟩
  have u := add_nonneg (sub_nonneg.mpr bound) (add_nonneg
    (mul_nonneg (sub_nonneg.mpr t.2.1) (nat_cut_nonnegative (digits i.succ r s)))
    (add_nonneg (mul_nonneg (sub_nonneg.mpr t.2.2) (nat_cut_nonnegative (digits j.succ r s)))
      (mul_nonneg t.1 (sub_nonneg.mpr h))))
  exact le_trans u (le_of_eq (by unfold gauge; ring))

end PHI1Paper.FourLink
