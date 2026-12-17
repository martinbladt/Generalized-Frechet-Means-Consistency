module
public import PHI1Paper.LocalBisectors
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

open CutEuclidean PHI1Paper.FiniteCoordinateCompactness
variable {f : Tangent n → X} {g : X → Tangent n}

structure CoordinatesAt (d : DistanceData C X) (p : X) (R : C)
    (f : Tangent n → X) (g : X → Tangent n) : Prop where
  normal : NormalBall d p f R
  inverse : ∀ a, d.dist p a≤R → f (g a)=a ∧ norm (g a)=d.dist p a
  exactRadius : ∀ v, norm v≤R → d.dist p (f v)=norm v

theorem hs : cutHalf≤1 := (le_add_of_nonneg_right cutHalf_nonnegative).trans_eq cutHalf_add_self

include em in
theorem continuation (h : CoordinatesAt d p R f g) (m : d.dist a p≤R)
    (u : 0≤t) (v : t≤1) (e : Extends d a p x t) :
    x=f (-(t • g a)) := by
  obtain ⟨i,j⟩ := h.inverse a ((d.symmetric _ _).trans_le m)
  rw [d.symmetric p a] at j
  have l := (mul_le_mul_of_nonneg_right v (d.nonnegative a p)).trans_eq (one_mul _)
  have k := e.2.trans_le (l.trans m)
  obtain ⟨b,w,r⟩ := h.normal.lift x k
  have q : norm (t • g a)=norm b := by rw [scaled_norm u,j,r,e.2]
  have z : d.dist (f b) (f (t • g a))=norm b+norm (t • g a) := by
    have d1 := h.exactRadius (t • g a) (q.trans_le (r.trans_le k))
    rw [w,r]
    apply BracketedReal.le_antisymm
    · exact (d.triangle x p _).trans_eq (by rw [d.symmetric x p,d1])
    have b1 := h.normal.segment (g a) (j.trans_le m) t u v
    rw [i,j] at b1
    have b2 := (d.triangle x (f (t • g a)) a).trans (BracketedReal.add_le_add le_rfl b1)
    rw [d.symmetric x a,show d.dist a x=_ from e.1] at b2
    apply le_of_add_le_add_right (a:=(1-t)*d.dist a p)
    exact (le_of_eq (by rw [scaled_norm u,j];ring)).trans b2
  have eq := h.normal.antipode em (r.trans_le k) (q.trans_le (r.trans_le k)) q.symm z
  exact w.symm.trans (congrArg f eq)

/-- Doubling an initial coordinate produces a point beyond the endpoint.
No uniqueness of a midpoint is among the chart hypotheses. -/
theorem beyond (h : CoordinatesAt d p R f g) (m : d.dist p y+d.dist p y≤R) :
    ∃ a, Between d p y a ∧ d.dist y a=d.dist p y := by
  have l := (le_add_of_nonneg_right (d.nonnegative p y)).trans m
  obtain ⟨j,r⟩ := h.inverse y l
  let v := (1+1:C) • g y
  have q : norm v=d.dist p y+d.dist p y := by
    unfold v
    rw [scaled_norm (add_pos CutAtomCompletion.one_positive CutAtomCompletion.one_positive).le,r,add_mul,one_mul]
  have w : cutHalf • v=g y := by
    unfold v
    rw [smul_smul,mul_add,mul_one,cutHalf_add_self,unitScale]
  have t := h.normal.segment v (q.trans_le m) cutHalf cutHalf_nonnegative hs
  rw [w,j,q,show 1-cutHalf=cutHalf from sub_eq_iff_eq_add.mpr cutHalf_add_self.symm,
    mul_add,cutHalf_mul_add_self] at t
  have b := (h.exactRadius _ (q.trans_le m)).trans q
  have z := d.triangle p y (f v)
  rw [b] at z
  have e := BracketedReal.le_antisymm t (le_of_add_le_add_left z)
  exact ⟨f v,by rw [Between,e,b],e⟩

theorem mid_distance (r : Between d x w y) (m : d.dist w x=d.dist w y) :
    d.dist y w=cutHalf*d.dist x y := by
  rw [d.symmetric y w,show d.dist x y=_ from r,d.symmetric x w,m,mul_add,cutHalf_mul_add_self]

include em in
theorem one_midpoint {f' : Tangent n → X} {g' : X → Tangent n}
    (j : CoordinatesAt d x R f g) (k : CoordinatesAt d y R f' g')
    (m : d.dist x y+d.dist x y≤R) {v : X}
    (u : Between d x w y) (l : d.dist w x=d.dist w y)
    (s : Between d x v y) (t : d.dist v x=d.dist v y) : w=v := by
  obtain ⟨a,b,c⟩ := beyond j m
  have ca := (d.symmetric a y).trans c
  have m' := ca.trans_le ((le_add_of_nonneg_right (d.nonnegative x y)).trans m)
  have r : Extends d a y w cutHalf := ⟨(b.pre u).2.flip,by rw [ca,mid_distance u l]⟩
  have r' : Extends d a y v cutHalf := ⟨(b.pre s).2.flip,by rw [ca,mid_distance s t]⟩
  exact (continuation em k m' cutHalf_nonnegative hs r).trans
    (continuation em k m' cutHalf_nonnegative hs r').symm

def UniformCharts (d : DistanceData C X) (n : ℕ) :=
  ∀ p, ∃ (r : Q) (R : C), 0<r ∧ 0<R ∧ ∀ x, d.dist p x≤ofBase r →
    ∃ f g, CoordinatesAt (n:=n) d x R f g

theorem neighborhoods (u : UniformCharts d n) : NormalNeighborhoods d n := by
  intro p
  obtain ⟨r,R,h,_,k⟩ := u p
  obtain ⟨f,g,a⟩ := k p (((d.eq_zero_iff p p).mpr rfl).trans_le (ofBase_le_iff.mpr h.le))
  exact ⟨f,R,a.normal⟩

include em in
theorem local_midpoints (u : UniformCharts d n) : LocalMidpoints d := by
  intro p
  obtain ⟨r,R,h,k,l⟩ := u p
  obtain ⟨t,a,b,v,_⟩ := smaller em (positive_gap h) k k
  let s := cutHalf*(cutHalf*t)
  have eq : (s+s)+(s+s)=t := by unfold s;rw [cutHalf_mul_add_self,cutHalf_mul_add_self]
  have ps : 0<s := (half_inside em (half_inside em a).1).1
  have le : s≤ofBase r := ((half_inside em (half_inside em a).1).2.le.trans
    (half_inside em a).2.le).trans b
  refine ⟨s,ps,?_⟩
  intro x y g j v₁ v₂
  obtain ⟨_,_,m⟩ := l x (g.trans le)
  obtain ⟨_,_,m'⟩ := l y (j.trans le)
  have z := (d.triangle x p y).trans (BracketedReal.add_le_add ((d.symmetric x p).trans_le g) j)
  exact one_midpoint em m m' ((BracketedReal.add_le_add z z).trans (eq.trans_le v))

include em in
theorem mean_of_charts (u : UniformCharts d n) (length : LengthConverse.Intrinsic d)
    (sy : IsolatedSymmetries d) (z : X) (c : C) : CenterConclusion d z n c :=
  local_outer_mean em z length (neighborhoods u) (local_midpoints em u) sy c

end LocalFlow

end PhiMeans.ChoiceFree.PHI1.Hausdorff
