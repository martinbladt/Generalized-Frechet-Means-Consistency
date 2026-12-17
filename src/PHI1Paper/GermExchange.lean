module
public import PHI1Paper.GeodesicGerms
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


namespace Germ
open CountableCharts Track Rinow LengthConverse
variable {U : ℕ → Set X} {p q : X} {F G : C → X → Prop} {s t : C}

/- Propagate a single short match. A farthest common point towards
the two endpoints exists by compactness, and any interior value can
be extended by applying the same isometry to the common arm. -/
include em in
theorem nonbranching (proper : BallCompact d) (div : Divisible d)
    (basis : Basis d U) (sy : Symmetric d) : Nonbranching d := by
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

  have pa := positive_distance d (Ne.symm t)
  have pb : 0<d.dist z b := by rw [d.symmetric z b,←e,d.symmetric a z];exact pa
  obtain ⟨v,hv,hw,pos⟩ := common em div proper basis sy az bz pa pb py
  obtain ⟨av,vy⟩ := az.pre hv.flip
  obtain ⟨bw,_⟩ := bz.pre hw.flip
  have g : Between d v x y := (vy.extend zx).1
  have h := minimal v av.fst ⟨av,bw,g⟩
  have p : d.dist a v<d.dist a z := by
    rw [show d.dist a z=_ from hv.flip,d.symmetric v z]
    exact lt_add_of_pos_right _ pos
  exact (not_le_of_gt p h).elim

include em in
theorem reverse (proper : BallCompact d) (div : Divisible d)
    (basis : Basis d U) (nb : Nonbranching d) {R : X ≃ X}
    (iso : ∀ a b, d.dist (R a) (R b)=d.dist a b) (fix : R z=z) (m : Matches d z R)
    (t : Between d x z y) (e : d.dist z x=d.dist z y) (p : 0<d.dist z x) :
    R x=y := by
  obtain ⟨F,h⟩ := arm em proper div basis z x
  obtain ⟨G,g⟩ := arm em proper div basis z y
  obtain ⟨s,ps,a,b,i,j,l⟩ := m x y t p (p.trans_eq e) F G h g
  have v := (g.inside j).2
  have zb := (g.inside j).1
  have u := Between.map iso (h.inside i).1
  have ix := iso z x
  rw [fix,l] at u
  rw [fix] at ix
  have ey : d.dist (R x) b=d.dist y b := by
    suffices d.dist (R x) b+d.dist b z=d.dist y b+d.dist b z from add_right_cancel this
    rw [←show d.dist (R x) z=_ from u.flip,←show d.dist y z=_ from zb.flip,
      d.symmetric (R x) z,d.symmetric y z,ix,e]
  exact nb (R x) y b z (ps.trans_eq (v.symm.trans (d.symmetric _ _))) ey u.flip zb.flip

include em in
theorem exchange (proper : BallCompact d) (l : Intrinsic d)
    (basis : Basis d U) (sy : Symmetric d) (ne : x≠y) : Nonempty (CutMetricSwap d x y) := by
  have div := divide_chord em proper l
  have nb := nonbranching em proper div basis sy
  obtain ⟨z,t,e,p⟩ := midpoint em div x y ne
  obtain ⟨R,i,f,m⟩ := sy z
  exact ⟨⟨R,i,reverse em proper div basis nb i f m t e p,
    reverse em proper div basis nb i f m t.flip e.symm (p.trans_eq e)⟩⟩

include em in
theorem centre (l : Intrinsic d) (basis : Basis d U) (loc : ∀ x, CompactAt d x)
    (comp : CompleteGraphs d) (sy : Symmetric d) (p : X) (n : ℕ) (c : C) :
    CenterConclusion d p n c := by
  have k := proper_graphs em l basis loc comp
  exact center_of_swaps em k p (fun y e => exchange em k l basis sy e.symm) n c

end Germ

end PhiMeans.ChoiceFree.PHI1.Hausdorff
