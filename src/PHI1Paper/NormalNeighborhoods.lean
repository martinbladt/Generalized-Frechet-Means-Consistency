module
public import PHI1Paper.LocalSymmetricMean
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



/-- The upper length estimate for straight coordinate chords, at
arbitrarily small relative error. All restrictions are local at zero. -/
def EuclideanUpper (d : DistanceData C X) (f : Tangent n → X) :=
  ∀ ε : C, 0<ε → ∃ R : C, 0<R ∧ LipBall d f R (1+ε)

include em in
theorem EuclideanUpper.estimate (h : EuclideanUpper d f) : TangentEstimate d f := by
  intro u v e pe
  let A := norm (u-v)
  have a : 0≤A := norm_nonnegative _
  obtain ⟨ε,pε,l⟩ := divide_pos em (add_pos_of_nonneg_of_pos a CutAtomCompletion.one_positive)
    (positive_gap pe)
  obtain ⟨R,pR,k⟩ := h ε pε
  obtain ⟨s,ps,su⟩ := divide_pos em
    (add_pos_of_nonneg_of_pos (norm_nonnegative u) CutAtomCompletion.one_positive) pR
  obtain ⟨r,pr,rv⟩ := divide_pos em
    (add_pos_of_nonneg_of_pos (norm_nonnegative v) CutAtomCompletion.one_positive) pR
  obtain ⟨t,pt,tu,tv,to1⟩ := smaller em ps pr CutAtomCompletion.one_positive
  have inside (x : Tangent n) (y : C) (le : t≤y) (eq : (norm x+1)*y=R) : norm (t • x)≤R := by
    rw [scaled_norm pt.le,_root_.mul_comm]
    exact (mul_le_mul (le_add_of_nonneg_right CutAtomCompletion.one_positive.le)
      le pt.le (BracketedReal.add_nonneg (norm_nonnegative _) CutAtomCompletion.one_positive.le)).trans_eq eq
  have b := k _ (inside u s tu su) _ (inside v r tv rv)
  rw [scaled_dist pt.le] at b
  have w : A*ε≤ofBase e := (mul_le_mul_of_nonneg_right
    (le_add_of_nonneg_right CutAtomCompletion.one_positive.le) pε.le).trans_eq l
  refine ⟨t,pt,to1,b.trans ?_⟩
  change (1+ε)*(t*A)≤t*(A+ofBase e)
  rw [show (1+ε)*(t*A)=t*(A+A*ε) by ring]
  exact mul_le_mul_of_nonneg_left (BracketedReal.add_le_add le_rfl w) pt.le

/-- Only minimizing radii inside one chart are used. Values of f
outside the chart have no geometric constraints. -/
structure NormalBall (d : DistanceData C X) (p : X) (f : Tangent n → X) (R : C) : Prop where
  positive : 0<R
  lift : ∀ x, d.dist p x≤R → ∃ u, f u=x ∧ norm u=d.dist p x
  segment : ∀ u, norm u≤R → ∀ t : C, 0≤t → t≤1 →
    d.dist (f (t • u)) (f u)≤(1-t)*norm u
  upper : EuclideanUpper d f

def NormalNeighborhoods (d : DistanceData C X) (n : ℕ) :=
  ∀ p, ∃ (f : Tangent n → X) (R : C), NormalBall d p f R

include em in
theorem NormalNeighborhoods.patch (a : NormalNeighborhoods d n) (p : X) : Patch d p n := by
  obtain ⟨f,R,h⟩ := a p
  obtain ⟨s,ps,l⟩ := h.upper 1 CutAtomCompletion.one_positive
  obtain ⟨r,pr,b,c,_⟩ := smaller em ps h.positive ps
  obtain ⟨t,pt,k⟩ := CutScalars.positive_lower_of_pos em pr
  refine ⟨f,s,_,t,ps.le,add_pos CutAtomCompletion.one_positive CutAtomCompletion.one_positive,pt,l,?_⟩
  intro x hx
  have le := hx.trans (ofBase_le_of_lower k)
  obtain ⟨v,e,g⟩ := h.lift x (le.trans c)
  exact ⟨v,g.trans_le (le.trans b),e⟩

include em in
theorem Patch.compact_at (g : Patch d p n) : LengthConverse.CompactAt d p := by
  obtain ⟨f,R,L,r,pr,pl,pt,lip,sur⟩ := g
  let K := {v : Tangent n | (euclid n).dist 0 v≤R}
  have eq (v : Tangent n) : v∈K ↔ norm v≤R := by
    change (euclid n).dist 0 v≤R ↔ _
    rw [(euclid n).symmetric,rad_eq]
  refine ⟨f '' K,?_,r,pt,?_⟩
  · apply PHI1Paper.FiniteCoordinateCompactness.HasFiniteCutOpenSubcovers.image
      (tangent_compact em n 0 R pr)
    intro ε pe
    obtain ⟨t,h,g⟩ := divide_pos em pl (positive_gap pe)
    obtain ⟨s,ps,a⟩ := CutScalars.positive_lower_of_pos em h
    refine ⟨s,ps,?_⟩
    intro x hx y hy k
    exact ((lip x ((eq _).mp hx) y ((eq _).mp hy)).trans
      (mul_le_mul_of_nonneg_left (k.trans (ofBase_le_of_lower a)) pl.le)).trans_eq g
  · intro x hx
    obtain ⟨v,b,e⟩ := sur x hx
    exact ⟨v,(eq _).mpr b,e⟩

include em in
theorem NormalBall.antipode {R : C} (h : NormalBall d p f R)
    {u v : Tangent n} (hu : norm u≤R) (hv : norm v≤R) (e : norm u=norm v)
    (a : d.dist (f u) (f v)=norm u+norm v) : u= -v := by
  apply euclidean_antipode u v e
  apply close_le em CutAtomCompletion.one_positive
  intro ε r
  obtain ⟨t,pt,lt,g⟩ := EuclideanUpper.estimate em h.upper u v ε r
  have m := (d.triangle (f u) (f (t • u)) (f v)).trans
    (BracketedReal.add_le_add ((d.symmetric _ _).trans_le (h.segment u hu t pt.le lt))
      ((d.triangle _ (f (t • v)) _).trans (BracketedReal.add_le_add g (h.segment v hv t pt.le lt))))
  have k : t*(norm u+norm v) ≤ t*(norm (u-v)+ofBase ε) := by
    calc
      _ = d.dist (f u) (f v) - ((1-t)*norm u+(1-t)*norm v) := by rw [a];ring
      _ ≤ _ := by
        rw [sub_le_iff_le_add]
        exact m.trans_eq (by ring)
  obtain ⟨b,hb,w⟩ := divide_pos em pt CutAtomCompletion.one_positive
  have x := mul_le_mul_of_nonneg_right k hb.le
  rw [_root_.mul_comm t,_root_.mul_comm t,_root_.mul_assoc,_root_.mul_assoc,w,mul_one,mul_one] at x
  rwa [one_mul]

include em in
theorem NormalNeighborhoods.opposites (a : NormalNeighborhoods d n) : LocalOpposites d := by
  intro z
  obtain ⟨f,r,h⟩ := a z
  have k := h.lift
  have p := h.positive
  refine ⟨r,p,?_⟩
  intro u v w l b c A B
  obtain ⟨i,hi,ei⟩ := k u l
  obtain ⟨j,hj,ej⟩ := k v (b.trans_le l)
  obtain ⟨m,hm,em'⟩ := k w (c.trans_le l)
  have t := NormalBall.antipode em h (ej.trans_le (b.trans_le l)) (ei.trans_le l) (by rw [ei,ej,b]) (by
    rw [hj,hi,ei,ej,d.symmetric z v];exact A)
  have y := NormalBall.antipode em h (em'.trans_le (c.trans_le l)) (ei.trans_le l) (by rw [ei,em',c]) (by
    rw [hm,hi,ei,em',d.symmetric z w];exact B)
  rw [←hj,←hm,t,y]

end PhiMeans.ChoiceFree.PHI1.Hausdorff

