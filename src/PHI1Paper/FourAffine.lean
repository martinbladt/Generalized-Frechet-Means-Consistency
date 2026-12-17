module
public import PHI1Paper.FourCells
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

def affine (i j : V) (a b : C) : Matrix C 4 := fun r s =>
  (1-a-b)*(mark em 0).val r s+(a*(mark em i.succ).val r s+b*(mark em j.succ).val r s)

theorem normalized (d : ProjectiveTree 4) : mass d.val=1 :=
  (mass_eq_one_iff_projectiveSlice _).mpr d.property.2

theorem reconstruct (d : ProjectiveTree 4) (r s : L) :
    direction (coordinates d.val) r s=d.val r s-(mark em 0).val r s := by
  rw [←center_eq_direction em four d.val d.property.1]
  change d.val r s-equi (mean d.val) r s=d.val r s-(star em four).val r s
  rw [mean,normalized,mul_one,star_matrix]

theorem unit_dir (i : V) (r s : L) :
    direction (unitCoefficient (slot i)) r s=(mark em i.succ).val r s-(mark em 0).val r s := by
  rw [←coordinates_clusterPoint em four (slot i),reconstruct em]
  rfl

theorem two_dir (i j : V) (a b : C) (r s : L) :
    direction (both i j a b) r s=affine em i j a b r s-(mark em 0).val r s := by
  have q : direction (both i j a b) r s=
      a*direction (unitCoefficient (slot i)) r s+b*direction (unitCoefficient (slot j)) r s := by
    simp only [direction,both,add_mul,mul_assoc,MaskAlgebra.finSum_add,finSum_mul_left]
  rw [q,unit_dir em,unit_dir em,affine]
  ring

theorem cell_eq (d : ProjectiveTree 4) (e : apart i j) (h : Supported (weight d) i j) :
    d.val=affine em i j (weight d i) (weight d j) := by
  funext r s
  have q := reconstruct em d r s
  rw [supported_eq ((petersen i j).mp e).1 _ h,two_dir em] at q
  exact sub_left_inj.mp q.symm

theorem affine_mass (i j : V) (a b : C) : mass (affine em i j a b)=1 := by
  calc
    _ = (1-a-b)*mass (mark em 0).val+
        (a*mass (mark em i.succ).val+b*mass (mark em j.succ).val) := by
      unfold mass affine
      rw [matSum_add,matSum_add,matSum_mul,matSum_mul,matSum_mul]
      ring
    _ = _ := by rw [normalized,normalized,normalized]; ring

theorem affine_diag (i j : V) (a b : C) (r : L) : affine em i j a b r r=0 := by
  rw [affine,(mark em 0).property.1.1,(mark em i.succ).property.1.1,
    (mark em j.succ).property.1.1]
  ring

theorem affine_sym (i j : V) (a b : C) (r s : L) :
    affine em i j a b r s=affine em i j a b s r := by
  rw [affine,affine,(mark em 0).property.1.2.1 r s,(mark em i.succ).property.1.2.1 r s,
    (mark em j.succ).property.1.2.1 r s]

include em in
theorem pullback_order {x y c t : C} (hc : 0≤c) (ht : c*t=1) (h : c*x≤c*y) : x≤y := by
  have hp : 0≤t := by
    rcases NativeClusterCoefficients.total em 0 t with u|u
    · exact u
    have q := mul_nonpos_of_nonneg_of_nonpos hc u
    rw [ht] at q
    exact False.elim (not_le_of_gt CutAtomCompletion.one_positive q)
  have q := mul_le_mul_of_nonneg_right h hp
  rw [mul_right_comm c x,mul_right_comm c y,ht,one_mul,one_mul] at q
  exact q

/-- A common positive contraction gives an actual small tree. Off the diagonal the
star is constant, so the strong triangle inequality expands back unchanged. -/
theorem affine_ultra (e : apart i j) (pa : 0≤a) (pb : 0≤b)
    (p : ∀ r s, 0≤affine em i j a b r s) : TreeClusterGeometry.IsUltrametric (affine em i j a b) := by
  refine ⟨affine_diag em i j a b,affine_sym em i j a b,p,?_⟩
  intro r s k
  by_cases h : r=s
  · subst s; exact .inl ((affine_diag em i j a b r).le.trans (p r k))
  by_cases hr : r=k
  · subst k; exact .inr (affine_sym em i j a b r s).le
  by_cases hs : s=k
  · subst k; exact .inl le_rfl
  have u := both_admissible e pa pb
  obtain ⟨c,t,hc,ht,q,_⟩ := exists_common_contraction em _ _ u u
  let y := smallCoefficientTree em four _ (admissible_scale _ u c hc) q
  have eq (m n : L) (ne : m≠n) :
      y.val m n-natInverse (Nat.choose 4 2)=c*affine em i j a b m n-c*natInverse (Nat.choose 4 2) := by
    have z := reconstruct em y m n
    have w : coordinates y.val=fun l => c*both i j a b l := coordinates_smallCoefficientTree em four _ _ _
    have f : (mark em 0).val m n=natInverse (Nat.choose 4 2) := by
      change (star em four).val m n=_
      rw [star_matrix,equi,if_neg ne]
    rw [w,direction_scale] at z
    dsimp only at z
    rw [two_dir em,f,mul_sub] at z
    exact z.symm
  have order (m : L) (ne : m≠k) (v : y.val r s≤y.val m k) :
      affine em i j a b r s≤affine em i j a b m k := by
    have z₁ := sub_le_sub v (le_refl (natInverse (Nat.choose 4 2)))
    rw [eq r s h,eq m k ne,sub_le_sub_iff_right] at z₁
    exact pullback_order em hc ht z₁
  exact (y.property.1.2.2.2 r s k).imp (order r hr) (order s hs)

theorem realize (e : apart i j) (pa : 0≤a) (pb : 0≤b)
    (p : ∀ r s, 0≤affine em i j a b r s) :
    ∃ d : ProjectiveTree 4, d.val=affine em i j a b ∧
      weight d i=a ∧ weight d j=b ∧ Supported (weight d) i j := by
  let d : ProjectiveTree 4 := ⟨affine em i j a b,affine_ultra em e pa pb p,
    (mass_eq_one_iff_projectiveSlice _).mp (affine_mass em i j a b)⟩
  have h := admissible_direction_injective em four _ _
      (coordinates_admissible em four d.val d.property.1) (both_admissible e pa pb) (by
        funext r s; rw [reconstruct em,two_dir em])
  have ne := ((petersen i j).mp e).1
  refine ⟨d,rfl,?_,?_,?_⟩
  · rw [weight,h,at_first ne]
  · rw [weight,h,at_second ne]
  intro k u v
  rw [weight,h,elsewhere u v]

end PHI1Paper.FourLink
