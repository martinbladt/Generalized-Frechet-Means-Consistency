module
public import PHI1Paper.MetricIntervals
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

/-- Local uniqueness of the point opposite a short radius, at equal distance. -/
def LocalOpposites (d : DistanceData C X) : Prop :=
  ∀ z, ∃ r : C, 0<r ∧ ∀ u v w, d.dist z u≤r → d.dist z v=d.dist z u →
    d.dist z w=d.dist z u → Between d v z u → Between d w z u → v=w

theorem positive_distance (d : DistanceData C X) {p y : X} (h : p≠y) : 0<d.dist p y :=
  lt_of_le_of_ne (d.nonnegative _ _) (fun t => h ((d.eq_zero_iff _ _).mp t.symm))

include em in
theorem smaller {u v w : C} (a : 0<u) (b : 0<v) (c : 0<w) :
    ∃ h : C, 0<h ∧ h≤u ∧ h≤v ∧ h≤w := by
  obtain ⟨i,p,t⟩ := CutScalars.positive_lower_of_pos em a
  obtain ⟨j,l,m⟩ := CutScalars.positive_lower_of_pos em b
  obtain ⟨k,s,g⟩ := CutScalars.positive_lower_of_pos em c
  exact ⟨_,positive_gap (lt_min p (lt_min l s)),
    (ofBase_le_iff.mpr (min_le_left _ _)).trans (ofBase_le_of_lower t),
    (ofBase_le_iff.mpr ((min_le_right _ _).trans (min_le_left _ _))).trans (ofBase_le_of_lower m),
    (ofBase_le_iff.mpr ((min_le_right _ _).trans (min_le_right _ _))).trans (ofBase_le_of_lower g)⟩

include em in
theorem nonbranching_of_local (proper : BallCompact d) (divide : Divisible d)
    (opp : LocalOpposites d) : Nonbranching d := by
  intro a b x y hp eq ax bx
  let P := fun z => Between d a z y ∧ Between d b z y ∧ d.dist z y = d.dist z x+d.dist x y
  have closed (p : X) : StaysClosed d (fun z => Between d p z y) :=
    (Scalar.const d (d.dist p y)).closed em ((distance_scalar d p).plus (scalar_distance d y))
  have cp : StaysClosed d P := (closed a).both em ((closed b).both em
    ((scalar_distance d y).closed em ((scalar_distance d x).plus (Scalar.const d _))))
  obtain ⟨z,_,⟨az,bz,zx⟩,minimal⟩ := minimize em (proper a _ (d.nonnegative a y))
    cp (distance_scalar d a) ⟨x,Between.fst (d:=d) (a:=a) (z:=x) (b:=y) ax,
      ax,bx,by rw [(d.eq_zero_iff x x).mpr rfl,_root_.zero_add]⟩
  have e : d.dist a z=d.dist b z := by
    suffices d.dist a z+d.dist z y=d.dist b z+d.dist z y from add_right_cancel this
    rw [←show d.dist a y=_ from az,←show d.dist b y=_ from bz,ax,bx,eq]
  rcases em (a=z) with t|t
  · rw [t,(d.eq_zero_iff _ _).mpr rfl] at e
    exact t.trans ((d.eq_zero_iff _ _).mp e.symm).symm
  have py : 0<d.dist z y := lt_of_lt_of_le hp (Between.snd (d:=d) (a:=z) (z:=x) (b:=y) zx)
  obtain ⟨r,pr,l⟩ := opp z
  obtain ⟨s,ps,sr,sa,sy⟩ := smaller em pr (positive_distance d (Ne.symm t)) py
  obtain ⟨u,eu,hu⟩ := divide z y s ps.le sy
  obtain ⟨v,ev,hv⟩ := divide z a s ps.le sa
  have sb : s≤d.dist z b := by rw [d.symmetric z b,←e,d.symmetric a z];exact sa
  obtain ⟨w,ew,hw⟩ := divide z b s ps.le sb
  obtain ⟨av,vy⟩ := Between.pre (d:=d) (a:=a) (z:=z) (b:=y) az hv.flip
  obtain ⟨bw,wy⟩ := Between.pre (d:=d) (a:=b) (z:=z) (b:=y) bz hw.flip
  have vw := l u v w (eu.trans_le sr) (ev.trans eu.symm) (ew.trans eu.symm)
    (vy.extend hu).2 (wy.extend hu).2
  subst w
  have g : Between d v x y := (vy.extend zx).1
  have h := minimal v av.fst ⟨av,bw,g⟩
  have p : d.dist a v<d.dist a z := by
    rw [show d.dist a z=_ from hv.flip,d.symmetric v z,ev]
    exact lt_add_of_pos_right _ ps
  exact (not_le_of_gt p h).elim

end PhiMeans.ChoiceFree.PHI1.Hausdorff

