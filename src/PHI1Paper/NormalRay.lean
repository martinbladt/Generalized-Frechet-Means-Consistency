module
public import PHI1Paper.MetricDifferential
public import PHI1Paper.RayConverse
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
theorem scaled_closed (h : NormalData d p f) {t : C} (pt : 0<t) :
    StaysClosed (euclid n) (fun v => d.dist (f (t • v)) p=t) := by
  intro v g
  obtain ⟨r,pr,l⟩ := (h.distance em p).closed em (Scalar.const _ t) (t • v) g
  obtain ⟨u,pu,tu⟩ := divide_pos em pt (positive_gap pr)
  obtain ⟨s,ps,su⟩ := CutScalars.positive_lower_of_pos em pu
  refine ⟨s,ps,?_⟩
  intro w e
  apply l (t • w)
  rw [scaled_dist pt.le]
  exact (mul_le_mul_of_nonneg_left (e.trans (ofBase_le_of_lower su)) pt.le).trans_eq tu

include em in
theorem long_direction (h : NormalData d p f) (opp : LocalOpposites d) (div : LocalSplitting d)
    (hu : ∀ R : C, ∃ x, R≤d.dist p x) {R : C} (pr : 0<R) :
    ∃ v, norm v=1 ∧ ∀ t : C, 0<t → t≤R → d.dist (f (t • v)) p=t := by
  obtain ⟨x,hx⟩ := hu R
  let D := d.dist p x
  have pd : 0<D := pr.trans_le hx
  obtain ⟨u,a,b⟩ := h.reach_local em opp div x
  obtain ⟨k,pk,e⟩ := divide_pos em pd CutAtomCompletion.one_positive
  let v := k • u
  have lift : D • v=u := by
    funext j
    change D*(k*u j)=u j
    rw [←_root_.mul_assoc,e,one_mul]
  have nv : norm v=1 := by rw [show v=k • u from rfl,scaled_norm pk.le,b,_root_.mul_comm];exact e
  refine ⟨v,nv,?_⟩
  intro t pt lt
  have m := h.arc em v t D pt.le (lt.trans hx)
  rw [lift,a,nv,mul_one] at m
  rw [d.symmetric]
  refine BracketedReal.le_antisymm ((h.short em _).trans_eq (by rw [scaled_norm pt.le,nv,mul_one])) ?_
  apply le_of_add_le_add_right (a:=D-t)
  rw [show t+(D-t)=D by ring]
  exact (d.triangle p (f (t • v)) x).trans (BracketedReal.add_le_add le_rfl m)

include em in
theorem ray_direction (h : NormalData d p f) (opp : LocalOpposites d) (div : LocalSplitting d)
    (hu : ∀ R : C, ∃ x, R≤d.dist p x) :
    ∃ v, norm v≤1 ∧ ∀ t : C, 0<t → d.dist (f (t • v)) p=t := by
  let K := {v : Tangent n | (euclid n).dist 0 v ≤ 1}
  let I := {t : C // 0<t}
  let U := fun t : I => {v : Tangent n | d.dist (f (t.val • v)) p ≠ t.val}
  have o : ∀ t, IsCutOpenIn (euclid n) K (U t) := by
    intro t v _ g
    obtain ⟨r,pr,l⟩ := scaled_closed em h t.property v g
    exact ⟨r,pr,fun w _ a => l w a⟩
  rcases em (∃ v∈K, ∀ t : I, d.dist (f (t.val • v)) p=t.val) with ⟨v,hv,g⟩|no
  · change (euclid n).dist 0 v ≤ 1 at hv
    rw [(euclid n).symmetric,rad_eq] at hv
    exact ⟨v,hv,fun t pt => g ⟨t,pt⟩⟩
  have cover : ∀ v∈K, ∃ t, v∈U t := by
    intro v hv
    rcases em (∃ t, v∈U t) with g|g
    · exact g
    apply False.elim
    apply no
    refine ⟨v,hv,?_⟩
    intro t
    rcases em (d.dist (f (t.val • v)) p=t.val) with e|e
    · exact e
    exact (g ⟨t,e⟩).elim
  obtain ⟨J,g⟩ := tangent_compact em n 0 1 CutAtomCompletion.one_positive.le I U o cover
  obtain ⟨R,pR,b⟩ := finite_upper (fun t : I => t.val) (fun t => t.property) J
  obtain ⟨v,hv,a⟩ := long_direction em h opp div hu pR
  have l : (euclid n).dist 0 v ≤ 1 := by rw [(euclid n).symmetric,rad_eq,hv]
  obtain ⟨t,ht,m⟩ := g v l
  exact (m (a _ t.property (b _ ht))).elim

include em in
theorem atlas_ray (length : LengthConverse.Intrinsic d) (a : NormalAtlas d n)
    (hu : ∀ R : C, ∃ x, R≤d.dist p x) :
    ∃ γ : C → X, γ 0=p ∧ ∀ s t : C, 0≤s → s≤t → d.dist (γ s) (γ t)=t-s := by
  obtain ⟨f,h,_⟩ := a p
  obtain ⟨v,hv,g⟩ := ray_direction em h (opposites_of_atlas em a) (local_splitting em a length) hu
  let γ := fun t : C => f (t • v)
  have z : γ 0=p := by unfold γ;rw [zeroScale,h.base]
  have y (t : C) (ht : 0≤t) : d.dist p (γ t)=t := by
    rcases em (0=t) with e|e
    · rw [←e,z]; exact (d.eq_zero_iff _ _).mpr rfl
    exact (d.symmetric _ _).trans (g t (lt_of_le_of_ne ht e))
  refine ⟨γ,z,?_⟩
  intro s t hs st
  refine BracketedReal.le_antisymm ((h.arc em v s t hs st).trans
    ((mul_le_mul_of_nonneg_left hv (sub_nonneg.mpr st)).trans_eq (mul_one _))) ?_
  have l := d.triangle p (γ s) (γ t)
  rw [y s hs,y t (hs.trans st)] at l
  exact sub_le_iff_le_add'.mpr l

include em in
theorem atlas_rational_ray (length : LengthConverse.Intrinsic d) (a : NormalAtlas d n)
    (hu : ∀ R : C, ∃ x, R≤d.dist p x) :
    ∃ ray, IsCutUnitRationalRay d ray := by
  obtain ⟨γ,_,g⟩ := atlas_ray em length a hu
  refine ⟨fun t => γ (ofBase t.val),?_⟩
  intro s t st
  rw [g _ _ (ofBase_le_iff.mpr s.property) (ofBase_le_iff.mpr st),
    sub_eq_add_neg,sub_eq_add_neg,ofBase_add,ofBase_neg]

end PhiMeans.ChoiceFree.PHI1.Hausdorff
