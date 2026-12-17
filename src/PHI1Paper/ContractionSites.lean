module
public import PHI1Paper.ExtrapolationBounds
@[expose] public section

namespace PhiMeans.ChoiceFree.PHI1.Hausdorff
open Set BracketedReal ExtendedCutIntegral
open PHI1ACFree.CompactAnalysis
set_option autoImplicit false
universe u
local notation "C" => CutReal
local notation "Q" => ConstructiveRational

private local instance (priority := 2500) : IsOrderedRing Q :=
  BracketedReal.orderedRingOfStrictLinearOrder
private local instance (priority := 2500) : NoMaxOrder Q :=
  ⟨fun a => ⟨a+1,lt_add_of_pos_right a ConstructiveRational.zero_lt_fraction_one⟩⟩
private local instance (priority := 2500) : AddLeftReflectLE Q where
  le_of_add_le_add_left h := IsOrderedCancelAddMonoid.le_of_add_le_add_left _ _ _ h
private local instance (priority := 2500) : AddRightReflectLE Q where
  le_of_add_le_add_right h := IsOrderedCancelAddMonoid.le_of_add_le_add_right _ _ _ h
private local instance : IsOrderedRing C := FiniteMeasurablePartition.cutOrderedRing
private local instance (priority := 2500) : AddLeftReflectLE C where
  le_of_add_le_add_left {a _ _} h := by
    have H := BracketedReal.add_le_add (le_rfl : -a ≤ -a) h
    simpa only [← _root_.add_assoc, neg_add_cancel, _root_.zero_add] using H
private local instance (priority := 2500) : AddRightReflectLE C where
  le_of_add_le_add_right {a _ _} h := by
    have H := BracketedReal.add_le_add h (le_rfl : -a ≤ -a)
    simpa only [_root_.add_assoc, add_neg_cancel, _root_.add_zero] using H
open PHI1ACFree PHI1Paper.Specialize
set_option maxHeartbeats 1300000
variable (em : ∀ P : Prop, P ∨ ¬P)
variable {X : Type} {d : DistanceData C X} {a b x y z w : X}


namespace LocalFlow
open Track
variable {p q : X} {R L s t a₀ b₀ : C} {n : ℕ}

variable {k m : C}

def Site (d : DistanceData C X) (p q : X) (R k : C) (z x : X) :=
  x∈boundedBisector d p q R ∧ Between d p z x ∧ d.dist p x=k*d.dist p z

include em in
theorem site_small (h : Site d p q R k z x) (pk : 0<k) (r : R≤k*s) :
    d.dist p z≤s := by
  apply le_of_cut_mul_le_mul_right (CutScalars.positive_lower_of_pos em pk)
  rw [mul_comm _ k,mul_comm s k]
  exact (h.2.2.ge.trans h.1.1).trans r

include em in
theorem site_onto (div : Divisible d) (pk : 1≤k) (h : x∈boundedBisector d p q R) :
    ∃ z, Site d p q R k z x := by
  have v := CutScalars.positive_lower_of_pos em (CutAtomCompletion.one_positive.trans_le pk)
  let t := cutRatio (d.dist p x) k v
  have e : k*t=d.dist p x := (mul_comm k t).trans (cutRatio_mul_cancel _ _ _)
  have a : 0≤t := by
    apply le_of_cut_mul_le_mul_right v
    rw [zero_mul,mul_comm t k,e];exact d.nonnegative _ _
  have j : t≤d.dist p x := (one_mul t).symm.le.trans ((mul_le_mul_of_nonneg_right pk a).trans_eq e)
  obtain ⟨z,u,l⟩ := div p x _ a j
  exact ⟨z,h,l,by rw [u,e]⟩

include em in
theorem separate (div : Divisible d) (nb : Nonbranching d) (ne : p≠q)
    (lt : k<m) (h : Site d p q R k z x) (g : Site d p q R m z y) : False := by
  have a : 0<d.dist p z := by
    apply lt_of_le_of_ne (d.nonnegative _ _)
    intro e
    have r := h.2.2
    rw [←e,mul_zero] at r
    exact ne (((d.eq_zero_iff _ _).mp r).trans
      ((d.eq_zero_iff _ _).mp (h.1.2.symm.trans r)).symm)
  have u : d.dist p x<d.dist p y := by
    rw [h.2.2,g.2.2]
    apply sub_pos.mp
    rw [←sub_mul]
    exact CutScalars.product_positive em _ _ (sub_pos.mpr lt) a
  obtain ⟨w,i,j,e⟩ := interpolate div g.2.1 h.2.1.fst u.le
  have eq : d.dist x z=d.dist w z := by
    rw [d.symmetric x z,d.symmetric w z,precedes_distance h.2.1,precedes_distance i,e]
  have same := nb x w z p (a.trans_eq (d.symmetric p z)) eq h.2.1.flip i.flip
  subst w
  have v : 0<d.dist x y := by rw [precedes_distance j];exact sub_pos.mpr u
  apply ne
  exact nb p q x y v h.1.2 j (by rw [←g.1.2,←h.1.2];exact j)

theorem large (j i : ℕ) : 1≤dilate j i :=
  (length_pos j).trans (le_add_of_nonneg_right (stretch_pos i).le)

include em in
theorem site_disjoint (div : Divisible d) (nb : Nonbranching d) (ne : p≠q)
    (j : ℕ) {i l : ℕ} (u : i≠l) (h : Site d p q R (dilate j i) z x)
    (g : Site d p q R (dilate j l) z y) : False := by
  have v : dilate j i≠dilate j l := fun e => u (stretch_inj (add_left_cancel e))
  rcases cut_le_total_of_em em (dilate j i) (dilate j l) with a|a
  · exact separate em div nb ne (lt_of_le_of_ne a v) h g
  exact separate em div nb ne (lt_of_le_of_ne a (Ne.symm v)) g h

include em in
theorem long_enough (R : C) (ps : 0<s) : ∃ j, ∀ i, R≤dilate j i*s := by
  obtain ⟨r,p,e⟩ := CutScalars.positive_lower_of_pos em ps
  obtain ⟨j,g⟩ := steps R p
  refine ⟨j,fun i => g.trans ?_⟩
  rw [nsmul_eq_mul]
  have a : (j:C)≤dilate j i :=
    (le_add_of_nonneg_right CutAtomCompletion.one_positive.le).trans (le_add_of_nonneg_right (stretch_pos i).le)
  exact (mul_le_mul_of_nonneg_left (ofBase_le_of_lower e)
    (SourceCentering.nat_cut_nonnegative j)).trans (mul_le_mul_of_nonneg_right a ps.le)

end LocalFlow

end PhiMeans.ChoiceFree.PHI1.Hausdorff
