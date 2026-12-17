module
public import PHI1Paper.BalancedVertex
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

def oriented (k : Fin 18) : V × V :=
  if h : k.val<15 then edge ⟨k.val,h⟩
  else (edge ⟨k.val-3,by omega⟩).swap

theorem triangles_unique : ∀ k l, oriented k=oriented l → k=l := by decide
theorem triangles_census : ∀ i j, (∃ k, oriented k=(i,j)) ↔
    apart i j ∧ (i<j ∨ balanced i j) := by decide

def simplex (u v : C) := 0≤u ∧ 0≤v ∧ u+v≤1
def triangle (i j : V) (u v : C) : Matrix C 4 := fun r s =>
  (1-u-v)*(mark em 0).val r s+u*(mark em i.succ).val r s+
    v*(if balanced i j then splitPoint em i j else (mark em j.succ).val) r s

theorem tri_nested (h : ¬balanced i j) (u v : C) :
    triangle em i j u v=affine em i j u v := by
  funext r s; rw [triangle,if_neg h,affine]; ring
theorem tri_balanced (h : balanced i j) (u v : C) :
    triangle em i j u v=affine em i j (u+tip*v) (tip*v) := by
  funext r s; rw [triangle,if_pos h,splitPoint,affine,affine]; ring

include em in
theorem nested_gauge (h : ¬balanced i j) :
    gauge i j a b≤5 ↔ a+b≤1 := by
  rw [gauge,low,if_neg h,Nat.cast_zero,zero_mul,sub_zero]
  have z := natInverse_cancel (by decide : 0<5)
  rw [Nat.cast_ofNat] at z
  constructor
  · intro p
    exact pullback_order em nn5 z (by rw [mul_one]; exact p)
  intro p
  exact (mul_le_mul_of_nonneg_left p nn5).trans (mul_one (5:C)).le

include em in
theorem balanced_part (h : balanced i j) (u v : C) (pu : 0≤u) :
    gauge i j (u+tip*v) (tip*v)≤5 ↔ u+v≤1 := by
  have t : gauge i j (u+tip*v) (tip*v)=5*(u+v) := by
    rw [gauge,low,if_pos h,Nat.cast_ofNat,lesser_right (le_add_of_nonneg_left pu)]
    calc
      _ = 5*u+4*tip*v := by ring
      _ = _ := by rw [tip4]; ring
  rw [t]
  have z := natInverse_cancel (by decide : 0<5)
  rw [Nat.cast_ofNat] at z
  constructor
  · intro p
    exact pullback_order em nn5 z (by rw [mul_one]; exact p)
  intro p
  exact (mul_le_mul_of_nonneg_left p nn5).trans (mul_one (5:C)).le

theorem tri_tree (e : apart i j) (h : simplex a b) :
    ∃ d : ProjectiveTree 4, d.val=triangle em i j a b ∧ Supported (weight d) i j ∧
      (if balanced i j then weight d i=a+tip*b ∧ weight d j=tip*b
       else weight d i=a ∧ weight d j=b) := by
  obtain ⟨pa,pb,t⟩ := h
  by_cases q : balanced i j
  · have u := mul_nonneg tip_pos pb
    have r := (balanced_part em q a b pa).mpr t
    obtain ⟨d,f,g,k,s⟩ := realize em e (add_nonneg pa u) u
      ((gauge_iff em e (add_nonneg pa u) u).mpr r)
    exact ⟨d,by rw [tri_balanced em q]; exact f,s,by rw [if_pos q]; exact ⟨g,k⟩⟩
  obtain ⟨d,f,g,k,s⟩ := realize em e pa pb
    ((gauge_iff em e pa pb).mpr ((nested_gauge em q).mpr t))
  exact ⟨d,by rw [tri_nested em q]; exact f,s,by rw [if_neg q]; exact ⟨g,k⟩⟩

theorem piece_cover (d : ProjectiveTree 4) (e : apart i j) (s : Supported (weight d) i j)
    (ord : i<j ∨ balanced i j) (side : balanced i j → weight d j≤weight d i) :
    ∃ k u v, simplex u v ∧ d.val=triangle em (oriented k).1 (oriented k).2 u v := by
  obtain ⟨k,r⟩ := (triangles_census i j).mpr ⟨e,ord⟩
  have p := (weight_cells em d).1
  have t := cell_eq em d e s
  have g := (gauge_iff em e (p i) (p j)).mp (by rw [←t];exact d.property.1.2.2.1)
  by_cases h : balanced i j
  · let u := weight d i-weight d j
    let v := natInverse 5*(4*weight d j)
    have pu : 0≤u := sub_nonneg.mpr (side h)
    have n4 := nat_cut_nonnegative 4
    rw [Nat.cast_ofNat] at n4
    have pv : 0≤v := mul_nonneg (natInverse_positive (by decide : 0<5)).le (mul_nonneg n4 (p _))
    have z := natInverse_cancel (by decide : 0<5)
    rw [Nat.cast_ofNat] at z
    have vb : tip*v=weight d j := by
      calc
        _ = 4*tip*natInverse 5*weight d j := by unfold v; ring
        _ = _ := by rw [tip4,z,one_mul]
    have ua : u+tip*v=weight d i := by rw [vb]; exact sub_add_cancel _ _
    have w := (balanced_part em h u v pu).mp (by rw [ua,vb];exact g)
    refine ⟨k,u,v,⟨pu,pv,w⟩,?_⟩
    rw [r]; exact t.trans (by rw [tri_balanced em h,ua,vb])
  refine ⟨k,weight d i,weight d j,⟨p i,p j,(nested_gauge em h).mp g⟩,?_⟩
  rw [r]; exact t.trans (tri_nested em h _ _).symm

theorem subdivision (M : Matrix C 4) :
    (∃ d : ProjectiveTree 4, d.val=M) ↔
      ∃ k u v, simplex u v ∧ M=triangle em (oriented k).1 (oriented k).2 u v := by
  constructor
  · rintro ⟨d,rfl⟩
    obtain ⟨_,i,j,e,s⟩ := weight_cells em d
    have er := (apart_symm _ _).mp e
    have sr : Supported (weight d) j i := fun k a b => s k b a
    by_cases h : balanced i j
    · rcases NativeClusterCoefficients.total em (weight d j) (weight d i) with t|t
      · exact piece_cover em d e s (.inr h) (fun _ => t)
      exact piece_cover em d er sr (.inr ⟨h.2,h.1⟩) (fun _ => t)
    rcases lt_or_gt_of_ne ((petersen i j).mp e).1 with l|l
    · exact piece_cover em d e s (.inl l) (fun q => (h q).elim)
    exact piece_cover em d er sr (.inl l) (fun q => (h ⟨q.2,q.1⟩).elim)
  rintro ⟨k,u,v,h,rfl⟩
  have e := ((triangles_census (oriented k).1 (oriented k).2).mp ⟨k,rfl⟩).1
  obtain ⟨d,t,_⟩ := tri_tree em e h
  exact ⟨d,t⟩

end PHI1Paper.FourLink
