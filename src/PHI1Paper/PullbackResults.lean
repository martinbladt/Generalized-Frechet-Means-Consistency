module
public import PHI1Paper.PullbackLength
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
variable {F : X → Tangent n → X} {G : X → X → Tangent n} {r : Q}

variable {A : (C → X) → C → Prop} {J : Tangent n → Tangent n → Tangent n}

/-- Two-point regularity combined with the pullback tensor description. -/
def RegularPullback (A : (C → X) → C → Prop) (n : ℕ) :=
  ∀ p, ∃ (R L : C) (F : X → Tangent n → X) (G : X → X → Tangent n), 0<R ∧ 0<L ∧
    (∀ x, Hausdorff.Nearby A p x R → ∃ J, Pullback A x R (F x) (G x) J) ∧
    (∀ b y, Hausdorff.Nearby A p b R → Hausdorff.Nearby A p y R →
      ∀ u v, norm u≤R → norm v≤R → ∀ l, Trip A b y l →
      ∃ s, Trip A (F b u) (F y v) s ∧ s≤L*(l+(euclid n).dist u v)) ∧
    (∀ b y, Hausdorff.Nearby A p b R → Hausdorff.Nearby A p y R →
      ∀ a w, Hausdorff.Nearby A b a R → Hausdorff.Nearby A y w R →
      ∀ l k, Trip A a w l → Trip A b y k →
      (euclid n).dist (G b a) (G y w)≤L*(l+k))


include em in
theorem reduce_pullback (a : RegularPullback A n) : RegularRoutes A n := by
  intro p
  obtain ⟨R,L,F,G,r,l,k,i,j⟩ := a p
  refine ⟨R,L,F,G,r,l,?_,i,j⟩
  intro x u
  obtain ⟨J,g⟩ := k x u
  exact ⟨gauss_ball em g,g.inverse⟩

def pullDistance (h : Routes A) (a : RegularPullback A n) :=
  distanceOfRoutes em h (to_normal (reduce_pullback em a))

theorem pullback_bisector [MeasurableSpace X] (h : Routes A) (a : RegularPullback A n)
    (borel : CutBorelMeasurable (pullDistance em h a)) {c : C}
    (H : Supplied (pullDistance em h a) n c)
    (proper : BallCompact (pullDistance em h a)) (ne : p≠q) (hc : 0≤c) :
    MeasurableSet (bisector (pullDistance em h a) p q) ∧
    H.mass (bisector (pullDistance em h a) p q)=some 0 :=
  route_bisector em h (reduce_pullback em a) borel H proper ne hc

theorem pullback_results (h : Routes A) (a : RegularPullback A n)
    (sy : RouteSymmetries A) (z : X) (c : C) (hc : 0≤c) :
    BallCompact (pullDistance em h a) ∧ CenterConclusion (pullDistance em h a) z n c ∧
    ∀ x y, x≠y → ¬Lower (pullDistance em h a) n c (bisector (pullDistance em h a) x y) 0 :=
  let sep := (gauss_charts (to_normal (reduce_pullback em a)) h).separated em
  regular_symmetric em (path_intrinsic em h sep) (regular_routes em h sep (reduce_pullback em a))
    (sy.isolated em h sep) z c hc

theorem euclidean_pull (x : Tangent n) (p : 0<R) :
    Pullback (flatPaths n) x R (fun v => x+v) (fun y => y-x) (fun _ w => w) := by
  have b := flat_gauss x p
  refine ⟨p,b.base,fun v _ => add_sub_cancel_left x v,⟨R,fun _ _ _ => rfl,?_⟩,b.radial,b.chords⟩
  intro γ l k e h
  constructor
  · intro t u w
    refine ⟨add_sub_cancel _ _,?_⟩
    have a := k.2 0 t le_rfl u w
    rw [e,sub_zero] at a
    exact ((euclid n).symmetric _ _).trans_le (a.trans
      ((mul_le_mul_of_nonneg_right w k.1).trans ((one_mul _).trans_le h)))
  intro ε u
  refine ⟨1,ConstructiveRational.zero_lt_fraction_one,?_⟩
  intro s t i j m _
  change norm ((γ t-x)-(γ s-x))≤_
  rw [sub_sub_sub_cancel_right]
  exact ((euclid n).symmetric (γ t) (γ s)).trans_le ((k.2 _ _ i j m).trans
    ((mul_comm _ _).trans_le (mul_le_mul_of_nonneg_right
      (le_add_of_nonneg_right (ofBase_le_iff.mpr u.le)) (sub_nonneg.mpr j))))

theorem add_dist (x y v w : Tangent n) : (euclid n).dist (x+v) (y+w)≤
    (euclid n).dist x y+(euclid n).dist v w := by
  change norm ((x+v)-(y+w))≤norm (x-y)+norm (v-w)
  rw [show (x+v)-(y+w)=(x-y)+(v-w) by abel]
  exact norm_add_le _ _

theorem sub_dist (x y v w : Tangent n) : (euclid n).dist (x-v) (y-w)≤
    (euclid n).dist x y+(euclid n).dist v w := by
  change norm ((x-v)-(y-w))≤norm (x-y)+norm (v-w)
  rw [show (x-v)-(y-w)=(x-y)+ -(v-w) by abel,←norm_neg (v-w)]
  exact norm_add_le _ _

theorem euclidean_regular (n : ℕ) : RegularPullback (flatPaths n) n := by
  intro p
  have o := CutAtomCompletion.one_positive
  refine ⟨1,1,fun b v => b+v,fun b x => x-b,o,o,fun b _ => ⟨_,euclidean_pull b o⟩,?_,?_⟩
  · intro b y _ _ u v _ _ l h
    exact ⟨_,flat_trip.mpr le_rfl,(add_dist b y u v).trans
      ((BracketedReal.add_le_add (flat_trip.mp h) le_rfl).trans_eq (one_mul _).symm)⟩
  intro b y _ _ a w _ _ l k i j
  exact (sub_dist a w b y).trans
    ((BracketedReal.add_le_add (flat_trip.mp i) (flat_trip.mp j)).trans_eq (one_mul _).symm)

include em in
theorem euclidean_joint (z : Tangent n) {c : C} (hc : 0≤c) :
    BallCompact (euclid n) ∧ CenterConclusion (euclid n) z n c ∧
    ∀ x y, x≠y → ¬Lower (euclid n) n c (bisector (euclid n) x y) 0 := by
  have u := pullback_results em (flat_routes n) (euclidean_regular n) (flat_symmetries n) z c hc
  unfold pullDistance distanceOfRoutes at u
  rw [flat_metric em] at u
  exact u

end LocalFlow

end PhiMeans.ChoiceFree.PHI1.Hausdorff
