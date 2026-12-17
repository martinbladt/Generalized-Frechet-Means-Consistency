module
public import PHI1Paper.FourGauge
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

def mate (i : V) : V := if h : i.val<6 then ⟨5-i.val,by omega⟩ else i
theorem mate_pair : ∀ i, cherry i → cherry (mate i) ∧ mate (mate i)=i ∧ mate i≠i := by decide
theorem mate_edge : ∀ i j, apart i j → cherry i → (mate i=j ↔ cherry j) := by decide

def correction (x : V → C) (i : V) := if cherry i then lesser (x i) (x (mate i)) else 0
def warp (α β : C) (x : V → C) (i : V) := α*x i+β*correction x i
def flatten := warp 5 (-3)
def liftCone := warp (2*natInverse 10) (3*natInverse 10)

theorem corr_eq (x : V → C) (h : cherry i) : correction x (mate i)=correction x i := by
  obtain ⟨u,v,_⟩ := mate_pair i h
  rw [correction,correction,if_pos u,if_pos h,v,lesser,lesser,sup_comm]

include em in
theorem corr_le (x : V → C) (p : ∀ k, 0≤x k) (i : V) :
    0≤correction x i ∧ correction x i≤x i := by
  unfold correction
  by_cases h : cherry i
  · rw [if_pos h]
    rcases NativeClusterCoefficients.total em (x i) (x (mate i)) with u|u
    · rw [lesser_left u]; exact ⟨p i,le_rfl⟩
    rw [lesser_right u]; exact ⟨p _,u⟩
  rw [if_neg h]; exact ⟨le_rfl,p i⟩

include em in
theorem corr_linear (x : V → C) (a b : C) (pa : 0≤a) (i : V) :
    correction (warp a b x) i=(a+b)*correction x i := by
  by_cases h : cherry i
  · rw [correction,if_pos h,warp,warp,corr_eq x h]
    rcases NativeClusterCoefficients.total em (x i) (x (mate i)) with u|u
    · rw [lesser_left (add_le_add_left (mul_le_mul_of_nonneg_left u pa) _),
        correction,if_pos h,lesser_left u,add_mul]
    rw [lesser_right (add_le_add_left (mul_le_mul_of_nonneg_left u pa) _),
      correction,if_pos h,lesser_right u,add_mul]
  rw [correction,correction,if_neg h,if_neg h,mul_zero]

theorem nn2 : 0≤(2:C) := by
  have q := nat_cut_nonnegative 2
  rw [Nat.cast_ofNat] at q; exact q
theorem nn3 : 0≤(3:C) := by
  have q := nat_cut_nonnegative 3
  rw [Nat.cast_ofNat] at q; exact q
theorem nn5 : 0≤(5:C) := by
  have q := nat_cut_nonnegative 5
  rw [Nat.cast_ofNat] at q; exact q
theorem nn10 : 0≤natInverse 10 := (natInverse_positive (by decide : 0<10)).le
theorem cancel10 : 10*natInverse 10=1 := by
  have z := natInverse_cancel (by decide : 0<10)
  rw [Nat.cast_ofNat] at z; exact z

include em in
theorem lift_flat (x : V → C) : liftCone (flatten x)=x := by
  funext k
  change 2*natInverse 10*(5*x k+ -3*correction x k)+
    3*natInverse 10*correction (warp 5 (-3) x) k=x k
  rw [corr_linear em x _ _ nn5]
  calc
    _ = 10*natInverse 10*x k := by ring
    _ = _ := by rw [cancel10,one_mul]

include em in
theorem flat_lift (x : V → C) : flatten (liftCone x)=x := by
  funext k
  change 5*(2*natInverse 10*x k+3*natInverse 10*correction x k)+
    -3*correction (warp (2*natInverse 10) (3*natInverse 10) x) k=x k
  rw [corr_linear em x _ _ (mul_nonneg nn2 nn10)]
  calc
    _ = 10*natInverse 10*x k := by ring
    _ = _ := by rw [cancel10,one_mul]

include em in
theorem warp_off {x : V → C} (p : ∀ k, 0≤x k) (s : Supported x i j) (a b : C) :
    Supported (warp a b x) i j := by
  intro k u v
  obtain ⟨q,r⟩ := corr_le em x p k
  have z := s k u v
  rw [z] at r
  rw [warp,z,le_antisymm r q,mul_zero,mul_zero,zero_add]

include em in
theorem flat_pos {x : V → C} (p : ∀ k, 0≤x k) (k : V) : 0≤flatten x k := by
  have q := add_nonneg (mul_nonneg nn2 (p k))
    (mul_nonneg nn3 (sub_nonneg.mpr (corr_le em x p k).2))
  exact le_trans q (le_of_eq (by unfold flatten warp; ring))

include em in
theorem lift_pos {x : V → C} (p : ∀ k, 0≤x k) (k : V) : 0≤liftCone x k :=
  add_nonneg (mul_nonneg (mul_nonneg nn2 nn10) (p k))
    (mul_nonneg (mul_nonneg nn3 nn10) (corr_le em x p k).1)

theorem off_corr {x : V → C} (p : ∀ k, 0≤x k) (s : Supported x i j)
    (e : apart i j) (no : ¬balanced i j) : correction x i=0 := by
  by_cases h : cherry i
  · have ne : mate i≠j := fun t => no ⟨h,(mate_edge i j e h).mp t⟩
    rw [correction,if_pos h,s _ (mate_pair i h).2.2 ne,lesser_right (p i)]
  rw [correction,if_neg h]

theorem flat_gauge {x : V → C} (p : ∀ k, 0≤x k) (s : Supported x i j) (e : apart i j) :
    flatten x i+flatten x j=gauge i j (x i) (x j) := by
  unfold flatten warp gauge low
  by_cases h : balanced i j
  · have q := (mate_edge i j e h.1).mpr h.2
    have r := corr_eq x h.1
    rw [q] at r
    rw [r,correction,if_pos h.1,q,if_pos h,Nat.cast_ofNat]
    ring
  have s' : Supported x j i := fun k a b => s k b a
  rw [off_corr p s e h,off_corr p s' ((apart_symm _ _).mp e) (fun u => h ⟨u.2,u.1⟩),
    if_neg h,Nat.cast_zero]
  ring

end PHI1Paper.FourLink
