module
public import PHI1Paper.InvariantMean
public import PHI1Paper.BasisGrowth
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



/-- Compactness of one closed ball suffices to attain all path splits
from its center up to that radius. -/
theorem short_split (em : ∀ P : Prop, P ∨ ¬P) (length : LengthConverse.Intrinsic d)
    {R : C} (k : HasFiniteCutOpenSubcovers.{0,0} d {x | d.dist p x≤R})
    (y : X) (r : C) (hr : 0≤r) (rR : r≤R) (hy : r≤d.dist p y) :
    ∃ x, d.dist p x=r ∧ Between d p x y := by
  obtain ⟨v,e,_⟩ := LengthConverse.split em length p y r hr hy 1
    ConstructiveRational.zero_lt_fraction_one
  obtain ⟨x,_,b,g⟩ := minimize em k
    ((distance_scalar d p).closed em (Scalar.const d r)) (scalar_distance d y) ⟨v,e.trans_le rR,e⟩
  refine ⟨x,b,BracketedReal.le_antisymm (d.triangle _ _ _) ?_⟩
  apply close_le em CutAtomCompletion.one_positive
  intro ε t
  obtain ⟨z,j,w⟩ := LengthConverse.split em length p y r hr hy ε t
  rw [_root_.one_mul]
  exact (BracketedReal.add_le_add b.le (g z (j.trans_le rR) j)).trans w


include em in
theorem compact_local_splits (loc : ∀ z, LengthConverse.CompactAt d z)
    (length : LengthConverse.Intrinsic d) : LocalSplitting d := by
  intro z
  obtain ⟨K,k,r,pr,g⟩ := loc z
  have b : HasFiniteCutOpenSubcovers.{0,0} d {x | d.dist z x≤ofBase r} := by
    refine k.closed_subset_of_em em g ?_
    intro x _ no
    obtain ⟨s,ps,l⟩ := isCutOpenIn_compl_closedBall_of_em d em z r x trivial no
    exact ⟨s,ps,fun y _ => l y trivial⟩
  exact ⟨_,positive_gap pr,short_split em length b⟩

include em in
theorem short_nonbranching (divide : LocalSplitting d) (opp : LocalOpposites d)
    (a b x y : X) (hp : 0<d.dist x y) (eq : d.dist a x=d.dist b x)
    (ax : Between d a x y) (bx : Between d b x y)
    {R : C} (k : HasFiniteCutOpenSubcovers.{0,0} d {w | d.dist a w≤R})
    (small : d.dist a y≤R) : a=b := by
  let P := fun z => Between d a z y ∧ Between d b z y ∧ d.dist z y = d.dist z x+d.dist x y
  have closed (p : X) : StaysClosed d (fun z => Between d p z y) :=
    (Scalar.const d (d.dist p y)).closed em ((distance_scalar d p).plus (scalar_distance d y))
  have cp : StaysClosed d P := (closed a).both em ((closed b).both em
    ((scalar_distance d y).closed em ((scalar_distance d x).plus (Scalar.const d _))))
  obtain ⟨z,_,⟨az,bz,zx⟩,minimal⟩ := minimize em k
    cp (distance_scalar d a) ⟨x,(Between.fst (d:=d) (a:=a) (z:=x) (b:=y) ax).trans small,
      ax,bx,by rw [(d.eq_zero_iff x x).mpr rfl,_root_.zero_add]⟩
  have e : d.dist a z=d.dist b z := by
    suffices d.dist a z+d.dist z y=d.dist b z+d.dist z y from add_right_cancel this
    rw [←show d.dist a y=_ from az,←show d.dist b y=_ from bz,ax,bx,eq]
  rcases em (a=z) with t|t
  · rw [t,(d.eq_zero_iff _ _).mpr rfl] at e
    exact t.trans ((d.eq_zero_iff _ _).mp e.symm).symm
  have py : 0<d.dist z y := lt_of_lt_of_le hp (Between.snd (d:=d) (a:=z) (z:=x) (b:=y) zx)
  obtain ⟨r,pr,l⟩ := opp z
  obtain ⟨D,pD,step⟩ := divide z
  obtain ⟨c,pc,cr,cD,_⟩ := smaller em pr pD pD
  obtain ⟨s,ps,sc,sa,sy⟩ := smaller em pc (positive_distance d (Ne.symm t)) py
  obtain ⟨u,eu,hu⟩ := step y s ps.le (sc.trans cD) sy
  obtain ⟨v,ev,hv⟩ := step a s ps.le (sc.trans cD) sa
  have sb : s≤d.dist z b := by rw [d.symmetric z b,←e,d.symmetric a z];exact sa
  obtain ⟨w,ew,hw⟩ := step b s ps.le (sc.trans cD) sb
  obtain ⟨av,vy⟩ := Between.pre (d:=d) (a:=a) (z:=z) (b:=y) az hv.flip
  obtain ⟨bw,wy⟩ := Between.pre (d:=d) (a:=b) (z:=z) (b:=y) bz hw.flip
  have vw := l u v w (eu.trans_le (sc.trans cr)) (ev.trans eu.symm) (ew.trans eu.symm)
    (vy.extend hu).2 (wy.extend hu).2
  subst w
  have g : Between d v x y := (vy.extend zx).1
  have h := minimal v (av.fst.trans small) ⟨av,bw,g⟩
  have p : d.dist a v<d.dist a z := by
    rw [show d.dist a z=_ from hv.flip,d.symmetric v z,ev]
    exact lt_add_of_pos_right _ ps
  exact (not_le_of_gt p h).elim

include em in
theorem short_reverse (div : LocalSplitting d) (opp : LocalOpposites d)
    (R : X ≃ X) (iso : ∀ a b, d.dist (R a) (R b)=d.dist a b) (fix : R z=z)
    {r : C} (pr : 0<r) (germ : ∀ x, d.dist z x≤r → Between d x z (R x))
    (t : Between d x z y) (e : d.dist z x=d.dist z y) (p : 0<d.dist z x)
    {D : C} (k : HasFiniteCutOpenSubcovers.{0,0} d {w | d.dist y w≤D})
    (small : d.dist y z≤D) :
    R x=y := by
  obtain ⟨l,pl,unique⟩ := opp z
  obtain ⟨A,pA,step⟩ := div z
  obtain ⟨u0,pu,ur,uA,_⟩ := smaller em pr pA pA
  obtain ⟨s,ps,su,sl,sx⟩ := smaller em pu pl p
  obtain ⟨a,u,za⟩ := step x s ps.le (su.trans uA) sx
  obtain ⟨b,v,zb⟩ := step y s ps.le (su.trans uA) (sx.trans e.le)
  have ia := iso z a
  have ix := iso z x
  rw [fix] at ia ix
  have h : Between d a z b := ((t.pre za.flip).2.extend zb).2
  have eq := unique a (R a) b (u.trans_le sl) ia (v.trans u.symm)
    (germ a (u.trans_le (su.trans ur))).flip h.flip
  have g : Between d z b (R x) := by
    unfold Between
    rw [←eq,ix,ia,iso]
    exact za
  have ey : d.dist (R x) b=d.dist y b := by
    suffices d.dist (R x) b+d.dist b z=d.dist y b+d.dist b z from add_right_cancel this
    rw [←show d.dist (R x) z=_ from g.flip,←show d.dist y z=_ from zb.flip,
      d.symmetric (R x) z,d.symmetric y z,ix,e]
  exact (short_nonbranching em div opp y (R x) b z (ps.trans_eq (v.symm.trans (d.symmetric _ _))) ey.symm zb.flip g.flip k small).symm


end PhiMeans.ChoiceFree.PHI1.Hausdorff
