module
public import PHI1Paper.GaussCharts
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



variable {A : (C → X) → C → Prop}

/-- The equality case of the radial length comparison at a break
between two pieces of the same length. -/
def RadialEquality (A : (C → X) → C → Prop) (x : X) (f : Tangent n → X)
    (g : X → Tangent n) (R : C) : Prop :=
  ∀ y w l, Trip A x w l → Trip A w y l → l+l≤R → norm (g y)=l+l →
    w=f (cutHalf • g y)

/-- One lower bound on chart radii near each center.
All proximity conditions refer to actual trips. -/
def ConvexCharts (A : (C → X) → C → Prop) (n : ℕ) :=
  ∀ z, ∃ R : C, 0<R ∧ ∀ x, Nearby A z x R →
    ∃ (f : Tangent n → X), ∃ g, GaussBall A x f g R ∧ RadialEquality A x f g R

def RouteSymmetries (A : (C → X) → C → Prop) :=
  ∀ z, ∃ (S : X ≃ X) (R : C), (∀ x y l, Trip A x y l → Trip A (S x) (S y) l) ∧
    (∀ x, S (S x)=x) ∧ S z=z ∧ 0<R ∧ ∀ x, Nearby A z x R → S x=x → x=z

theorem ConvexCharts.charts (r : Routes A) (a : ConvexCharts A n) : GaussCharts A n := by
  intro z
  obtain ⟨R,p,k⟩ := a z
  obtain ⟨f,g,h,_⟩ := k z ⟨0,r.constant z,p.le⟩
  exact ⟨f,g,R,h⟩

include em in
theorem half_inside {R : C} (p : 0<R) :
    0<cutHalf*R ∧ cutHalf*R<R := by
  have pos : 0<cutHalf*R := CutScalars.product_positive em _ _
    (positive_gap (natReciprocal_pos 1)) p
  exact ⟨pos,(lt_add_of_pos_right _ pos).trans_eq (cutHalf_mul_add_self R)⟩

theorem RouteSymmetries.isolated (r : Routes A) (s : SeparatedRoutes A)
    (k : RouteSymmetries A) : IsolatedSymmetries (pathMetric em r s) := by
  intro z
  obtain ⟨S,R,act,rev,e,p,l⟩ := k z
  obtain ⟨pr,lt⟩ := half_inside em p
  exact ⟨S,_,route_isometry em r s S rev act,rev,e,pr,fun x h =>
    l x (near_of_lt em r s (h.trans_lt lt))⟩

theorem ConvexCharts.midpoints (r : Routes A) (s : SeparatedRoutes A)
    (a : ConvexCharts A n) : LocalMidpoints (pathMetric em r s) := by
  let d := pathMetric em r s
  intro z
  obtain ⟨R,p,k⟩ := a z
  obtain ⟨ps,lt⟩ := half_inside em p
  obtain ⟨pt,tle⟩ := half_inside em ps
  let t := cutHalf*(cutHalf*R)
  have bd : t+t<R := (cutHalf_mul_add_self _).trans_lt lt
  have tr : t<R := tle.trans lt
  refine ⟨t,pt,?_⟩
  intro x y l b
  obtain ⟨f,g,h,e⟩ := k x (near_of_lt em r s (l.trans_lt tr))
  have small : d.dist x y<R := ((d.triangle x z y).trans
    (BracketedReal.add_le_add ((d.symmetric _ _).trans_le l) b)).trans_lt bd
  obtain ⟨_,ny,_⟩ := h.realized em r s (near_of_lt em r s small)
  have atMid (w : X) (u : Between d x w y) (m : d.dist w x=d.dist w y) :
      w=f (cutHalf • g y) := by
    have same := (d.symmetric x w).trans m
    have twice : d.dist x y=d.dist x w+d.dist x w := by
      unfold Between at u
      rw [u,same]
    have wx : d.dist x w≤t := by
      have le := twice.symm.trans_le ((d.triangle x z y).trans
        (BracketedReal.add_le_add ((d.symmetric _ _).trans_le l) b))
      rcases cut_le_total_of_em em (d.dist x w) t with o|o
      · exact o
      exact le_of_add_le_add_right ((BracketedReal.add_le_add le_rfl o).trans le)
    have ww := (d.triangle z x w).trans (BracketedReal.add_le_add l wx)
    obtain ⟨_,_,j,_⟩ := k w (near_of_lt em r s (ww.trans_lt bd))
    have wy := same.symm.trans_le wx
    have a1 := (h.realized em r s (near_of_lt em r s (wx.trans_lt tr))).2.2
    have a2 : Trip A w y (d.dist w y) :=
      (j.realized em r s (near_of_lt em r s (wy.trans_lt tr))).2.2
    rw [←same] at a2
    exact e _ _ _ a1 a2 (twice.symm.trans_le small.le) (ny.trans twice)
  intro u v um ue vm ve
  exact (atMid u um ue).trans (atMid v vm ve).symm

def curveMetric (r : Routes A) (a : ConvexCharts A n) : DistanceData C X :=
  pathMetric em r ((a.charts r).separated em)

theorem curve_windows [MeasurableSpace X] {c : C} (r : Routes A)
    (a : ConvexCharts A n) (i : RouteSymmetries A)
    (H : Supplied (curveMetric em r a) n c) (hc : 0≤c) (z : X) : FiniteWindows H z :=
  local_symmetric_finite em (path_intrinsic em r _) ((a.charts r).normal em r)
    (a.midpoints em r _) (i.isolated em r _) H hc z

theorem curve_symmetric_mean {c : C} (z : X) (r : Routes A) (a : ConvexCharts A n)
    (i : RouteSymmetries A) (hc : 0≤c) :
    let d := curveMetric em r a
    letI : MeasurableSpace X := cutBorelSpace d
    ∀ (H : Supplied d n c) (μ : CutMeasure X) (ρ φ : C → C),
    HasPositiveLowerBound μ.total →
    (∀ t, 0≤t → 0≤ρ t) → (∀ t, 0≤t → 0≤φ t) →
    StrictAntiOn ρ (metricDistanceInterval d) → StrictMonoOn φ (Ici 0) →
    HasCoherentWindowDensity μ
      (H.volume em (curve_windows em r a i H hc z)).windows
      (fun x => ρ (d.dist z x)) →
    (∀ y, HasFiniteValue μ (fun x => φ (d.dist y x))) →
    radialMinimizers μ d φ = {z} :=
  local_symmetric_mean em z (path_intrinsic em r _) ((a.charts r).normal em r)
    (a.midpoints em r _) (i.isolated em r _) hc


end PhiMeans.ChoiceFree.PHI1.Hausdorff
