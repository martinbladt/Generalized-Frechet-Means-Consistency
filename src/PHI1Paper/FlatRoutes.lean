module
public import PHI1Paper.CurveSymmetries
public import PHI1Paper.CurveBisectors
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



/-- A Euclidean path with a speed budget. Pauses are allowed.
An admissible budget need not be the least such bound. -/
def flatPaths (n : ℕ) (γ : C → Tangent n) (l : C) :=
  0≤l ∧ SpeedBound (euclid n) γ l

variable {u v w z₀ : Tangent n} {l : C}
def affinePath (u v : Tangent n) (t : C) := u+t • (v-u)

theorem translated (z u v : Tangent n) :
    (euclid n).dist (z+u) (z+v)=(euclid n).dist u v := by
  change norm (z+u-(z+v))=norm (u-v)
  rw [add_sub_add_left_eq_sub]

theorem parallel (z v : Tangent n) {t s : C} (ts : t≤s) :
    (euclid n).dist (z+t • v) (z+s • v)=(s-t)*norm v := by
  rw [translated,(euclid n).symmetric]
  change norm (s • v-t • v)=_
  have step : s • v-t • v=(s-t) • v := by
    funext j
    change s*v j-t*v j=(s-t)*v j
    rw [sub_mul]
  rw [step,scaled_norm (sub_nonneg.mpr ts)]

theorem flat_trip : Trip (flatPaths n) u v l ↔ (euclid n).dist u v≤l := by
  constructor
  · rintro ⟨γ,⟨_,b⟩,rfl,rfl⟩
    have h := b 0 1 le_rfl CutAtomCompletion.one_positive.le le_rfl
    rwa [sub_zero,one_mul] at h
  intro h
  refine ⟨affinePath u v,⟨((euclid n).nonnegative _ _).trans h,?_⟩,?_,?_⟩
  · intro s t _ le _
    unfold affinePath
    rw [parallel _ _ le]
    apply mul_le_mul_of_nonneg_left _ (sub_nonneg.mpr le)
    exact ((euclid n).symmetric v u).trans_le h
  · rw [affinePath,zeroScale,_root_.add_zero]
  · rw [affinePath,unitScale,add_sub_cancel]

theorem flat_routes (n : ℕ) : Routes (flatPaths n) where
  positive _ _ h := h.1
  connected _ _ := ⟨_,flat_trip.mpr le_rfl⟩
  constant _ := flat_trip.mpr (((euclid n).eq_zero_iff _ _).mpr rfl).le
  back _ _ _ t := flat_trip.mpr (((euclid n).symmetric _ _).trans_le (flat_trip.mp t))
  append x y z _ _ t k := flat_trip.mpr (((euclid n).triangle x y z).trans
    (BracketedReal.add_le_add (flat_trip.mp t) (flat_trip.mp k)))
  restrict _ _ h u v a b c := flat_trip.mpr (h.2 u v a b c)

theorem flat_distance (s : SeparatedRoutes (flatPaths n)) (u v : Tangent n) :
    (pathMetric em (flat_routes n) s).dist u v=(euclid n).dist u v :=
  BracketedReal.le_antisymm (((flat_routes n).glb em u v).2 _ (flat_trip.mpr le_rfl))
    (((flat_routes n).glb em u v).1 _ (fun _ t => flat_trip.mp t))

theorem flat_metric (s : SeparatedRoutes (flatPaths n)) :
    pathMetric em (flat_routes n) s=euclid n := by
  have eq := funext (fun x => funext (flat_distance em s x))
  generalize he : pathMetric em (flat_routes n) s=d at *
  generalize hz : euclid n=e at *
  cases d
  cases e
  dsimp only at eq
  cases eq
  rfl

theorem flat_gauss (z : Tangent n) {R : C} (r : 0<R) :
    GaussBall (flatPaths n) z (fun v => z+v) (fun y => y-z) R := by
  refine ⟨r,_root_.add_zero z,?_,?_,?_⟩
  · intro y l t _
    exact ⟨add_sub_cancel _ _,((euclid n).symmetric y z).trans_le (flat_trip.mp t)⟩
  · intro u _ t _ le
    apply flat_trip.mpr
    have e := parallel z u le
    rw [unitScale] at e
    exact e.le
  · intro ε p
    refine ⟨R,r,?_⟩
    intro x _ y _
    refine ⟨_,flat_trip.mpr (translated z x y).le,?_⟩
    rw [add_mul,one_mul]
    exact le_add_of_nonneg_right (mul_nonneg p.le ((euclid n).nonnegative _ _))

theorem flat_radial (x : Tangent n) (R : C) :
    RadialEquality (flatPaths n) x (fun v => x+v) (fun y => y-x) R := by
  intro y w l j k _ e
  have wx := ((euclid n).symmetric w x).trans_le (flat_trip.mp j)
  have yw := ((euclid n).symmetric y w).trans_le (flat_trip.mp k)
  have lo : l+l≤(euclid n).dist y w+(euclid n).dist w x :=
    e.symm.trans_le ((euclid n).triangle y w x)
  have a : norm (y-w)=l := BracketedReal.le_antisymm yw
    (le_of_add_le_add_right (lo.trans (BracketedReal.add_le_add le_rfl wx)))
  have b : norm (x-w)=l := ((euclid n).symmetric x w).trans
    (BracketedReal.le_antisymm wx (le_of_add_le_add_left (lo.trans (BracketedReal.add_le_add yw le_rfl))))
  have opp := euclidean_antipode (y-w) (x-w) (a.trans b.symm) (by
    rw [a,b,sub_sub_sub_cancel_right,e])
  have dbl : y-x=(w-x)+(w-x) := by
    rw [←sub_add_sub_cancel y w x,opp,neg_sub]
  change w=x+cutHalf • (y-x)
  rw [dbl]
  have h : cutHalf • (w-x+(w-x))=w-x := by
    funext i
    change cutHalf*((w-x) i+(w-x) i)=(w-x) i
    rw [mul_add,cutHalf_mul_add_self]
  rw [h,add_sub_cancel]

theorem flat_convex (n : ℕ) : ConvexCharts (flatPaths n) n :=
  fun _ => ⟨1,CutAtomCompletion.one_positive,fun x _ =>
    ⟨_,_,flat_gauss x CutAtomCompletion.one_positive,flat_radial x 1⟩⟩


end PhiMeans.ChoiceFree.PHI1.Hausdorff
