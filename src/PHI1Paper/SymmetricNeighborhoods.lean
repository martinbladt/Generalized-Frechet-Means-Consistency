module
public import PHI1Paper.NormalNeighborhoods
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
theorem midpoint_near (length : LengthConverse.Intrinsic d)
    {r : C} (k : HasFiniteCutOpenSubcovers.{0,0} d {u | d.dist z u≤r+r})
    (l : d.dist z x≤r) (g : d.dist z y≤r) (e : x≠y) :
    ∃ w, Between d x w y ∧ d.dist w x=d.dist w y ∧ 0<d.dist w x := by
  let s := cutHalf*d.dist x y
  have pos : 0<s := CutScalars.product_positive em _ _
    (positive_gap (natReciprocal_pos 1)) (positive_distance d e)
  have he : s+s=d.dist x y := cutHalf_mul_add_self _
  have small : s≤r := by
    have le := he.trans_le ((d.triangle x z y).trans
      (BracketedReal.add_le_add ((d.symmetric _ _).trans_le l) g))
    rcases cut_le_total_of_em em s r with h|h
    · exact h
    exact le_of_add_le_add_right ((BracketedReal.add_le_add le_rfl h).trans le)
  have cmp : HasFiniteCutOpenSubcovers.{0,0} d {w | d.dist x w≤r} :=
    compact_ball_subset em k (fun w h => (d.triangle z x w).trans (BracketedReal.add_le_add l h))
  obtain ⟨w,t,a⟩ := short_split em length cmp y s pos.le small
    ((le_add_of_nonneg_right pos.le).trans he.le)
  have h : s=d.dist w y := by
    suffices s+s=s+d.dist w y from add_left_cancel this
    exact he.trans ((show d.dist x y=_ from a).trans (by rw [t]))
  exact ⟨w,a,(d.symmetric _ _).trans (t.trans h),pos.trans_eq (t.symm.trans (d.symmetric _ _))⟩

include em in
theorem local_reflections_of_isolated (length : LengthConverse.Intrinsic d)
    (loc : ∀ z, LengthConverse.CompactAt d z) (con : LocalMidpoints d)
    (sy : IsolatedSymmetries d) : LocalReflections d := by
  intro z
  obtain ⟨R,r,i,j,a,b,g⟩ := sy z
  obtain ⟨s,t,h⟩ := con z
  have two : 0<(1:C)+1 := add_pos CutAtomCompletion.one_positive CutAtomCompletion.one_positive
  obtain ⟨u,pu,eu⟩ := divide_pos em two b
  obtain ⟨q,pq,compact⟩ := small_closed_ball em (loc z)
  obtain ⟨v,pv,ev⟩ := UniformSimpleApproximation.exists_rational_half pq
  rw [←ev,ofBase_add] at compact
  obtain ⟨δ,pδ,ds,du,dv⟩ := smaller em t pu (positive_gap pv)
  refine ⟨R,δ,i,a,pδ,?_⟩
  intro x l
  have k := i z x
  rw [a] at k
  rcases em (x=R x) with e|e
  · have m : u+u=r := by simpa only [add_mul,one_mul] using eu
    have y := g x ((l.trans du).trans ((le_add_of_nonneg_right pu.le).trans m.le)) e.symm
    rw [←e,y]
    unfold Between
    rw [(d.eq_zero_iff _ _).mpr rfl,_root_.zero_add]
  obtain ⟨w,wx,ww,_⟩ := midpoint_near em length compact (l.trans dv) (k.trans_le (l.trans dv)) e
  have rw' : Between d x (R w) (R x) := by
    have v := i (R x) w
    rw [j] at v
    unfold Between
    rw [v,i,d.symmetric (R x) w,_root_.add_comm,d.symmetric w x]
    exact wx
  have rw'' : d.dist (R w) x=d.dist (R w) (R x) := by
    have y := i w (R x)
    rw [j] at y
    rw [y,i,ww]
  have fixed := h x (R x) (l.trans ds) (k.trans_le (l.trans ds)) (R w) w rw' rw'' wx ww
  have le : d.dist x w≤d.dist z x := by
    have v := d.triangle x z (R x)
    rw [show d.dist x (R x)=_ from wx,←ww,d.symmetric w x,k,d.symmetric x z] at v
    rcases cut_le_total_of_em em (d.dist x w) (d.dist z x) with l'|l'
    · exact l'
    exact le_of_add_le_add_right ((BracketedReal.add_le_add le_rfl l').trans v)
  have wle : d.dist z w≤r := by
    refine (d.triangle z x w).trans ((BracketedReal.add_le_add (l.trans du)
      (le.trans (l.trans du))).trans_eq ?_)
    simpa only [add_mul,one_mul] using eu
  exact g w wle fixed ▸ wx


include em in
theorem NormalNeighborhoods.locally_compact (a : NormalNeighborhoods d n) :
    ∀ x, LengthConverse.CompactAt d x :=
  fun x => Patch.compact_at em (NormalNeighborhoods.patch em a x)

include em in
theorem local_symmetric_proper (length : LengthConverse.Intrinsic d)
    (a : NormalNeighborhoods d n) (con : LocalMidpoints d) (sy : IsolatedSymmetries d) :
    BallCompact d :=
  reflections_proper em (a.locally_compact em) length (a.opposites em)
    (local_reflections_of_isolated em length (a.locally_compact em) con sy)

include em in
theorem local_symmetric_finite [MeasurableSpace X] {c : C}
    (length : LengthConverse.Intrinsic d) (a : NormalNeighborhoods d n)
    (con : LocalMidpoints d) (sy : IsolatedSymmetries d)
    (H : Supplied d n c) (hc : 0≤c) (z : X) : FiniteWindows H z :=
  reflection_windows em (a.locally_compact em) length (a.opposites em)
    (local_reflections_of_isolated em length (a.locally_compact em) con sy) H hc (a.patch em z)

include em in
theorem local_symmetric_mean {c : C} (z : X) (length : LengthConverse.Intrinsic d)
    (a : NormalNeighborhoods d n) (con : LocalMidpoints d) (sy : IsolatedSymmetries d) (hc : 0≤c) :
    letI : MeasurableSpace X := cutBorelSpace d
    ∀ (H : Supplied d n c) (μ : CutMeasure X) (ρ φ : C → C),
    HasPositiveLowerBound μ.total →
    (∀ t, 0≤t → 0≤ρ t) → (∀ t, 0≤t → 0≤φ t) →
    StrictAntiOn ρ (metricDistanceInterval d) → StrictMonoOn φ (Ici 0) →
    HasCoherentWindowDensity μ
      (H.volume em (local_symmetric_finite em length a con sy H hc z)).windows
      (fun x => ρ (d.dist z x)) →
    (∀ y, HasFiniteValue μ (fun x => φ (d.dist y x))) →
    radialMinimizers μ d φ = {z} :=
  local_hausdorff_mean em z length (a.locally_compact em) (a.opposites em)
    (local_reflections_of_isolated em length (a.locally_compact em) con sy) (a.patch em z) hc


end PhiMeans.ChoiceFree.PHI1.Hausdorff
