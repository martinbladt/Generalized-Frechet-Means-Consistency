module
public import PHI1Paper.ExtendedArea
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

open CutEuclidean PHI1Paper.FiniteCoordinateCompactness
variable {n : ℕ} {p : X} {f : Tangent n → X}



include em in
/-- Two realized radii uniformly separating a small neighborhood from a
competitor. The center may be isolated and the spectrum need not be an interval. -/
theorem radius_gap (d : DistanceData C X) {p y : X} (ne : y≠p) :
    ∃ (U : Set X) (a b : C), IsCutOpenIn d univ U ∧ p∈U ∧
      a∈range (d.dist p) ∧ b∈range (d.dist p) ∧ a<b ∧
      ∀ x∈U, d.dist p x≤a ∧ b≤d.dist y x := by
  have ball (s : C) (ps : 0<s) : ∃ U : Set X, IsCutOpenIn d univ U ∧ p∈U ∧
      ∀ x∈U, d.dist p x≤s := by
    obtain ⟨r,pr,k⟩ := CutScalars.positive_lower_of_pos em ps
    refine ⟨cutRationalOpenBall d p r,isCutOpenIn_cutRationalOpenBall _ _ _ _,
      ⟨0,pr,?_⟩,?_⟩
    · exact ((d.eq_zero_iff p p).mpr rfl).le
    rintro x ⟨t,lt,l⟩
    exact (l.trans (ofBase_le_iff.mpr lt.le)).trans (ofBase_le_of_lower k)
  rcases em (∃ r : C, 0<r ∧ ∀ x, d.dist p x≤r → x=p) with ⟨r,pr,h⟩|h
  · obtain ⟨U,u,pU,g⟩ := ball r pr
    refine ⟨U,0,d.dist p y,u,pU,⟨p,(d.eq_zero_iff p p).mpr rfl⟩,
      ⟨y,rfl⟩,positive_distance d ne.symm,?_⟩
    intro x e
    rw [h _ (g _ e)]
    exact ⟨((d.eq_zero_iff _ _).mpr rfl).le,(d.symmetric _ _).le⟩
  have acc (r : C) (pr : 0<r) : ∃ x, 0<d.dist p x ∧ d.dist p x≤r := by
    rcases em (∃ x, 0<d.dist p x ∧ d.dist p x≤r) with t|t
    · exact t
    refine (h ⟨r,pr,?_⟩).elim
    intro x g
    rcases em (x=p) with e|e
    · exact e
    exact (t ⟨x,positive_distance d (Ne.symm e),g⟩).elim
  obtain ⟨v,pv,q⟩ := acc _ (half_inside em (positive_distance d ne.symm)).1
  obtain ⟨t,l⟩ := half_inside em pv
  obtain ⟨w,pw,j⟩ := acc _ t
  obtain ⟨U,u,pU,g⟩ := ball _ pw
  have lt := j.trans_lt l
  refine ⟨U,_,_,u,pU,⟨w,rfl⟩,⟨v,rfl⟩,lt,?_⟩
  intro x e
  have a := g x e
  have b := (a.trans lt.le).trans q
  have c := (BracketedReal.add_le_add b q).trans_eq (cutHalf_mul_add_self _)
  exact ⟨a,(le_of_add_le_add_left (c.trans (d.triangle p x y))).trans_eq (d.symmetric x y)⟩

include em in
theorem anti_realized {ρ : C → C} (dec : StrictAntiOn ρ (range (d.dist p)))
    {a b : C} (i : a∈range (d.dist p)) (j : b∈range (d.dist p)) (l : a≤b) :
    ρ b≤ρ a := by
  rcases em (a=b) with e|e
  · exact (congrArg ρ e.symm).le
  exact (dec i j (lt_of_le_of_ne l e)).le

include em in
theorem loss_mono {φ : C → C} (inc : StrictMonoOn φ (Ici 0))
    {a b : C} (i : 0≤a) (l : a≤b) : φ a≤φ b := by
  rcases em (a=b) with e|e
  · exact (congrArg φ e).le
  exact (inc i (i.trans l) (lt_of_le_of_ne l e)).le

include em in
theorem factor_gap {a b : C} (i : 0≤b) (l : b<a) : ∃ k : C, 1<k ∧ k*b≤a := by
  obtain ⟨t,pt,e⟩ := divide_pos em (add_pos_of_nonneg_of_pos i CutAtomCompletion.one_positive)
    (sub_pos.mpr l)
  have f : t*b≤a-b := by
    rw [_root_.mul_comm]
    exact (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right CutAtomCompletion.one_positive.le)
      pt.le).trans_eq e
  exact ⟨1+t,lt_add_of_pos_right _ pt,by rw [add_mul,one_mul];exact le_sub_iff_add_le'.mp f⟩


end PhiMeans.ChoiceFree.PHI1.Hausdorff
