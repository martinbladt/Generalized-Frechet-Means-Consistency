module
public import PHI1Paper.InfinitesimalSymmetry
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

open CutEuclidean
variable {n : ℕ} {p : X} {f : Tangent n → X}

/-- A pointwise isometry with infinitesimal action minus the identity.
There is no selection of a family of isometries. -/
def PointReflections (d : DistanceData C X) (n : ℕ) :=
  ∀ z, ∃ (f : Tangent n → X) (R : X ≃ X), NormalData d z f ∧ TangentEstimate d f ∧
    (∀ a b, d.dist (R a) (R b)=d.dist a b) ∧ R z=z ∧ ReversingDerivative d f R

theorem PointReflections.atlas (s : PointReflections d n) : NormalAtlas d n := by
  intro z
  obtain ⟨f,_,h,e,_⟩ := s z
  exact ⟨f,h,e⟩

include em in
theorem inner_step (div : Divisible d) (p : 0<d.dist z x) {r : C} (pr : 0<r) :
    ∃ a, 0<d.dist z a ∧ d.dist z a≤r ∧ Between d z a x ∧ 0<d.dist a x := by
  let l := cutHalf*d.dist z x
  have pl : 0<l := CutScalars.product_positive em _ _
    (positive_gap (natReciprocal_pos 1)) p
  have e : l+l=d.dist z x := cutHalf_mul_add_self _
  obtain ⟨t,pt,tr,tl,_⟩ := smaller em pr pl pl
  have ht := tl.trans_lt ((lt_add_of_pos_right _ pl).trans_eq e)
  obtain ⟨a,u,v⟩ := div z x t pt.le ht.le
  refine ⟨a,pt.trans_eq u.symm,u.trans_le tr,v,?_⟩
  apply lt_of_le_of_ne (d.nonnegative _ _)
  intro k
  have b : d.dist z x=t := by rw [show d.dist z x=_ from v,u,←k,_root_.add_zero]
  exact (ne_of_lt ht) b.symm

include em in
theorem derivative_exchange (div : Divisible d) (nb : Nonbranching d)
    (h : NormalData d z f) (est : TangentEstimate d f)
    {R : X ≃ X} (i : ∀ a b, d.dist (R a) (R b)=d.dist a b) (fix : R z=z)
    (m : ReversingDerivative d f R)
    (t : Between d x z y) (e : d.dist z x=d.dist z y) (p : 0<d.dist z x) :
    R x=y := by
  obtain ⟨r,pr,k⟩ := h.chart
  obtain ⟨a,pa,ar,za,ax⟩ := inner_step em div p pr
  obtain ⟨b,v,zb⟩ := div z y _ pa.le (za.fst.trans_eq e)
  have ia := i z a
  have ix := i z x
  rw [fix] at ia ix
  obtain ⟨u,hu,eu⟩ := k a ar
  obtain ⟨w,hw,ew⟩ := k (R a) (ia.trans_le ar)
  obtain ⟨j,hj,ej⟩ := k b (v.trans_le ar)
  have c := transported_lift em nb h i fix m za ax hu hw eu ew
  have line : Between d a z b := ((t.pre za.flip).2.extend zb).2
  have cj := antipodal_lifts em h est (u:=j) (v:=u) (by rw [ej,v,eu])
    (by rw [hj,hu,ej,eu,d.symmetric z b];exact line.flip)
  have eq : R a=b := by rw [←hw,←hj,c,cj]
  have g : Between d z b (R x) := by
    have q := za.map i
    rwa [fix,eq] at q
  have ey : d.dist (R x) b=d.dist y b := by
    suffices d.dist (R x) b+d.dist b z=d.dist y b+d.dist b z from add_right_cancel this
    rw [←show d.dist (R x) z=_ from g.flip,←show d.dist y z=_ from zb.flip,
      d.symmetric (R x) z,d.symmetric y z,ix,e]
  exact nb (R x) y b z (pa.trans_eq (v.symm.trans (d.symmetric _ _))) ey g.flip zb.flip

include em in
theorem derivative_involution (div : Divisible d) (nb : Nonbranching d)
    (h : NormalData d z f) {R : X ≃ X}
    (i : ∀ a b, d.dist (R a) (R b)=d.dist a b) (fix : R z=z)
    (m : ReversingDerivative d f R) (x : X) : R (R x)=x := by
  rcases em (z=x) with e|e
  · rw [←e,fix,fix]
  obtain ⟨r,pr,k⟩ := h.chart
  obtain ⟨a,pa,ar,za,ax⟩ := inner_step em div (positive_distance d e) pr
  have ia := i z a
  have ib := i z (R a)
  have ix := i z x
  have iy := i z (R x)
  have aa := za.map i
  rw [fix] at ia ib ix iy aa
  obtain ⟨u,hu,eu⟩ := k a ar
  obtain ⟨v,hv,ev⟩ := k (R a) (ia.trans_le ar)
  obtain ⟨w,hw,ew⟩ := k (R (R a)) (ib.trans_le (ia.trans_le ar))
  have g := transported_lift em nb h i fix m za ax hu hv eu ev
  have k' := transported_lift em nb h i fix m aa (ax.trans_eq (i _ _).symm) hv hw ev ew
  have eq : R (R a)=a := by rw [←hw,k',g,neg_neg,hu]
  have bb := aa.map i
  rw [fix,eq] at bb
  exact nb _ _ a z (pa.trans_eq (d.symmetric _ _)) (by rw [←eq,i,i,eq]) bb.flip za.flip

include em in
theorem PointReflections.swap (proper : BallCompact d) (length : LengthConverse.Intrinsic d)
    (s : PointReflections d n) (p y : X) (ne : y≠p) : Nonempty (CutMetricSwap d p y) := by
  have div := divide_chord em proper length
  have nb := nonbranching_of_local em proper div (opposites_of_atlas em s.atlas)
  obtain ⟨z,t,e,l⟩ := midpoint em div p y ne.symm
  obtain ⟨f,R,h,est,i,fix,m⟩ := s z
  have w := derivative_exchange em div nb h est i fix m t e l
  exact ⟨⟨R,i,w,by rw [←w]; exact derivative_involution em div nb h i fix m p⟩⟩

include em in
theorem derivative_symm {c : C} [MeasurableSpace (Tangent n)] (z : X)
    (proper : BallCompact d) (length : LengthConverse.Intrinsic d)
    (s : PointReflections d n)
    (tBorel : CutBorelMeasurable (euclid n)) (V : Volume (euclid n) 0 n c) :
    letI : MeasurableSpace X := cutBorelSpace d
    ∀ (H : Supplied d n c) (μ : CutMeasure X) (ρ φ : C → C),
    HasPositiveLowerBound μ.total →
    (∀ t, 0≤t → 0≤ρ t) → (∀ t, 0≤t → 0≤φ t) →
    StrictAntiOn ρ (metricDistanceInterval d) → StrictMonoOn φ (Ici 0) →
    HasCoherentWindowDensity μ (H.volume em (atlas_windows em proper length s.atlas tBorel V H z)).windows
      (fun x => ρ (d.dist z x)) →
    (∀ y, HasFiniteValue μ (fun x => φ (d.dist y x))) →
    radialMinimizers μ d φ = {z} := by
  let : MeasurableSpace X := cutBorelSpace d
  intro H μ ρ φ mass hr hf dec inc law fin
  let D := H.volume em (atlas_windows em proper length s.atlas tBorel V H z)
  have borel := cutBorelSpace_open_measurable d
  have compact : ∀ k, HasFiniteCutOpenSubcovers.{0,0} d (cutIntegerClosedBall d z k) :=
    fun k => proper z _ (ofBase_le_iff.mpr (by rw [Nat.cast_succ];exact add_nonneg (constructiveRational_natCast_nonnegative _) ConstructiveRational.zero_lt_fraction_one.le))
  apply symm_of_strictProfiles_cutBorelMetricSwaps em d z μ D.windows rfl ρ φ
    hr hf dec inc law ?_ ?_ fin
  · intro y ne
    obtain ⟨R⟩ := s.swap em proper length z y ne
    exact ⟨R,D.covariant R.equiv R.borel_measurable.1 R.isometry⟩
  · obtain ⟨w,hw⟩ := cutMeasureSupport_nonempty_of_proper d μ em borel z compact mass
    rcases em (w=z) with e|e
    · exact ball_positive em D μ borel hr dec law hw (Equiv.refl _)
        (fun _ _ => rfl) (fun _ a => a) e
    · obtain ⟨R⟩ := s.swap em proper length z w e
      exact ball_positive em D μ borel hr dec law hw R.equiv R.isometry
        R.borel_measurable.1 R.competitor

end PhiMeans.ChoiceFree.PHI1.Hausdorff
