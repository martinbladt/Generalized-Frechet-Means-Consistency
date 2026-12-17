module
public import PHI1Paper.ShortSplitting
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
theorem advance_local (h : NormalData d p f) (opp : LocalOpposites d) (div : LocalSplitting d)
    (v : Tangent n) (y : X) (ny : f v≠y) (nv : 0<norm v)
    (a : d.dist p (f v)=norm v) (b : Between d p (f v) y) :
    ∃ w, norm w+d.dist (f w) y=d.dist p y ∧ d.dist (f w) y<d.dist (f v) y := by
  obtain ⟨r,pr,U⟩ := opp (f v)
  obtain ⟨δ,L,t,_,g⟩ := h.speed v 1 CutAtomCompletion.one_positive.le
  obtain ⟨R,pR,chord⟩ := div (f v)
  obtain ⟨c,pc,cr,cy,cR⟩ := smaller em pr (positive_distance d ny) pR
  obtain ⟨j,pj,ej⟩ := divide_pos em nv pc
  obtain ⟨k,pk,kδ,k1,kj⟩ := smaller em (positive_gap t) CutAtomCompletion.one_positive pj
  let s := k*norm v
  have ps : 0<s := CutScalars.product_positive em _ _ pk nv
  have sc : s≤c := (mul_le_mul_of_nonneg_right kj nv.le).trans_eq
    ((_root_.mul_comm _ _).trans ej)
  have short : 1-k≤(1:C) := sub_le_self _ pk.le
  have long : (1:C)≤1+k := le_add_of_nonneg_right pk.le
  have left : cutDistanceData.dist 1 (1-k)≤ofBase δ :=
    (PHI1Paper.Specialize.bracket 1 t).mpr ⟨sub_le_sub_left kδ _,short.trans (le_add_of_nonneg_right (positive_gap t).le)⟩
  have right : cutDistanceData.dist 1 (1+k)≤ofBase δ :=
    (PHI1Paper.Specialize.bracket 1 t).mpr ⟨(sub_le_self _ (positive_gap t).le).trans long,BracketedReal.add_le_add le_rfl kδ⟩
  have mid : cutDistanceData.dist 1 1≤ofBase δ := ((cutDistanceData.eq_zero_iff 1 1).mpr rfl).trans_le (positive_gap t).le
  let u := f ((1-k) • v)
  let w := (1+k) • v
  have H : 0≤1-k := sub_nonneg.mpr k1
  have back : d.dist u (f v)=s := by
    have e := g _ _ left mid H short
    dsimp only at e
    rw [unitScale,show (1:C)-(1-k)=k by ring] at e
    exact e
  have front : d.dist (f v) (f w)=s := by
    have e := g _ _ mid right CutAtomCompletion.one_positive.le long
    dsimp only at e
    rw [unitScale,show (1:C)+k-1=k by ring] at e
    exact e
  have line : Between d u (f v) (f w) := by
    unfold Between
    rw [back,front]
    exact (g _ _ left right H (short.trans long)).trans (by unfold s; ring)
  have sub : Between d p u (f v) := by
    apply BracketedReal.le_antisymm (d.triangle _ _ _)
    have l := h.short em ((1-k) • v)
    rw [scaled_norm H] at l
    exact (BracketedReal.add_le_add l back.le).trans_eq (by rw [a];unfold s;ring)
  obtain ⟨z,e,hz⟩ := chord y s ps.le (sc.trans cR) (sc.trans cy)
  have ez := U u (f w) z ((d.symmetric _ _).trans_le (back.trans_le (sc.trans cr)))
    (front.trans (back.symm.trans (d.symmetric _ _))) (e.trans (back.symm.trans (d.symmetric _ _)))
    line.flip (((b.pre sub).2.extend hz).2.flip)
  subst z
  have goal : d.dist (f v) y=s+d.dist (f w) y := by
    rw [show d.dist (f v) y=_ from hz,front]
  refine ⟨w,?_,?_⟩
  · rw [show d.dist p y=_ from b,a,goal]
    unfold w s
    rw [scaled_norm (BracketedReal.add_nonneg CutAtomCompletion.one_positive.le pk.le)]
    ring
  rw [goal]
  exact lt_add_of_pos_left _ ps

include em in
theorem NormalData.reach_local (h : NormalData d p f) (opp : LocalOpposites d) (div : LocalSplitting d)
    (y : X) : ∃ v, f v=y ∧ norm v=d.dist p y := by
  have zero := (norm_eq_zero_iff (0 : Tangent n)).mpr rfl
  have N : Scalar (euclid n) norm := by
    have w : (fun x => (euclid n).dist x 0)=norm := funext rad_eq
    rw [←w]
    exact scalar_distance _ _
  let P := fun v => norm v+d.dist (f v) y=d.dist p y
  have cp : StaysClosed (euclid n) P :=
    (N.plus (h.distance em y)).closed em (Scalar.const _ _)
  have elig (v : Tangent n) (a : P v) : (euclid n).dist 0 v ≤ d.dist p y := by
    rw [(euclid n).symmetric,rad_eq]
    exact (le_add_of_nonneg_right (d.nonnegative (f v) y)).trans a.le
  have e : P 0 := by unfold P;rw [zero,h.base,_root_.zero_add]
  obtain ⟨v,_,eq,m⟩ := minimize em (tangent_compact em n 0 _ (d.nonnegative p y))
    cp (h.distance em y) ⟨0,elig _ e,e⟩
  change norm v+d.dist (f v) y=d.dist p y at eq
  rcases em (f v=y) with l|l
  · exact ⟨v,l,by rw [l,(d.eq_zero_iff _ _).mpr rfl,_root_.add_zero] at eq; exact eq⟩
  apply False.elim
  rcases em (v=0) with z|z
  · subst v
    obtain ⟨r,pr,u⟩ := h.chart
    rw [h.base] at l
    obtain ⟨R,pR,chord⟩ := div p
    obtain ⟨s,ps,sr,sy,sR⟩ := smaller em pr (positive_distance d l) pR
    obtain ⟨x,a,b⟩ := chord y s ps.le sR sy
    obtain ⟨w,hw,g⟩ := u x (a.trans_le sr)
    have pw : P w := by unfold P;rw [hw,g];exact (show d.dist p y=_ from b).symm
    have j := m w (elig _ pw) pw
    change d.dist (f 0) y≤d.dist (f w) y at j
    rw [h.base,hw,show d.dist p y=_ from b,a] at j
    exact (not_le_of_gt (lt_add_of_pos_left _ ps)) j
  have a : d.dist p (f v)=norm v := by
    apply BracketedReal.le_antisymm (h.short em v)
    have b := d.triangle p (f v) y
    rw [←eq] at b
    exact le_of_add_le_add_right b
  have hv : 0<norm v := lt_of_le_of_ne (norm_nonnegative v)
    (fun t => z ((norm_eq_zero_iff _).mp t.symm))
  obtain ⟨w,g,k⟩ := advance_local em h opp div v y l hv a (by unfold Between;rw [a,eq])
  exact (not_le_of_gt k) (m w (elig _ g) g)


/- Compactness of all closed balls is a consequence of local normal
coordinates on an intrinsic metric with globally defined radial maps. -/
include em in
theorem proper_of_atlas (a : NormalAtlas d n) (length : LengthConverse.Intrinsic d) :
    BallCompact d := by
  intro p R hr
  obtain ⟨f,h,_⟩ := a p
  exact h.compact_ball em R hr (fun y _ => h.reach_local em
    (opposites_of_atlas em a) (local_splitting em a length) y)

end PhiMeans.ChoiceFree.PHI1.Hausdorff
