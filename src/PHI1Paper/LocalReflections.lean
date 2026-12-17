module
public import PHI1Paper.LocalOpposites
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

/-- Only reversal inside a neighborhood of the fixed point is required. -/
def LocalReflections (d : DistanceData C X) : Prop :=
  ∀ z, ∃ (R : X ≃ X) (r : C), (∀ a b, d.dist (R a) (R b)=d.dist a b) ∧ R z=z ∧
    0<r ∧ ∀ x, d.dist z x≤r → Between d x z (R x)

include em in
theorem midpoint (div : Divisible d) (x y : X) (h : x≠y) :
    ∃ z, Between d x z y ∧ d.dist z x=d.dist z y ∧ 0<d.dist z x := by
  let s := cutHalf*d.dist x y
  have pos : 0<s := CutScalars.product_positive em _ _
    (positive_gap (natReciprocal_pos 1)) (positive_distance d h)
  have he : s+s=d.dist x y := cutHalf_mul_add_self _
  obtain ⟨z,t,a⟩ := div x y s pos.le ((le_add_of_nonneg_right pos.le).trans he.le)
  have w : s=d.dist z y := by
    suffices s+s=s+d.dist z y from add_left_cancel this
    exact he.trans ((show d.dist x y=_ from a).trans (by rw [t]))
  exact ⟨z,a,(d.symmetric _ _).trans (t.trans w),pos.trans_eq (t.symm.trans (d.symmetric _ _))⟩

include em in
theorem reverse_pair (div : Divisible d) (opp : LocalOpposites d) (nb : Nonbranching d)
    (R : X ≃ X) (iso : ∀ a b, d.dist (R a) (R b)=d.dist a b) (fix : R z=z)
    {r : C} (pr : 0<r) (germ : ∀ x, d.dist z x≤r → Between d x z (R x))
    (t : Between d x z y) (e : d.dist z x=d.dist z y) (p : 0<d.dist z x) :
    R x=y := by
  obtain ⟨l,pl,unique⟩ := opp z
  obtain ⟨s,ps,sr,sl,sx⟩ := smaller em pr pl p
  obtain ⟨a,u,za⟩ := div z x s ps.le sx
  obtain ⟨b,v,zb⟩ := div z y s ps.le (sx.trans e.le)
  have ia := iso z a
  have ix := iso z x
  rw [fix] at ia ix
  have h : Between d a z b := ((t.pre za.flip).2.extend zb).2
  have eq := unique a (R a) b (u.trans_le sl) ia (v.trans u.symm)
    (germ a (u.trans_le sr)).flip h.flip
  have g : Between d z b (R x) := by
    unfold Between
    rw [←eq,ix,ia,iso]
    exact za
  have ey : d.dist (R x) b=d.dist y b := by
    suffices d.dist (R x) b+d.dist b z=d.dist y b+d.dist b z from add_right_cancel this
    rw [←show d.dist (R x) z=_ from g.flip,←show d.dist y z=_ from zb.flip,
      d.symmetric (R x) z,d.symmetric y z,ix,e]
  exact nb (R x) y b z (ps.trans_eq (v.symm.trans (d.symmetric _ _))) ey g.flip zb.flip

include em in
theorem swap_of_local (proper : BallCompact d) (length : LengthConverse.Intrinsic d)
    (opp : LocalOpposites d) (sy : LocalReflections d) (p y : X) (h : y≠p) :
    Nonempty (CutMetricSwap d p y) := by
  have div := divide_chord em proper length
  have nb := nonbranching_of_local em proper div opp
  obtain ⟨z,t,e,l⟩ := midpoint em div p y h.symm
  obtain ⟨R,r,i,f,g,a⟩ := sy z
  exact ⟨⟨R,i,reverse_pair em div opp nb R i f g a t e l,
    reverse_pair em div opp nb R i f g a t.flip e.symm (l.trans_eq e)⟩⟩

theorem symm_local (em : ∀ P : Prop, P ∨ ¬P) (d : DistanceData C X) (p : X)
    (compact : BallCompact d) (length : LengthConverse.Intrinsic d)
    (opp : LocalOpposites d) (sy : LocalReflections d) :
    letI : MeasurableSpace X := cutBorelSpace d
    ∀ (n : ℕ) (c : C) (V : Volume d p n c) (μ : CutMeasure X) (ρ φ : C → C),
    HasPositiveLowerBound μ.total →
    (∀ t, 0≤t → 0≤ρ t) → (∀ t, 0≤t → 0≤φ t) →
    StrictAntiOn ρ (metricDistanceInterval d) → StrictMonoOn φ (Ici 0) →
    HasCoherentWindowDensity μ V.windows (fun x => ρ (d.dist p x)) →
    (∀ y, HasFiniteValue μ (fun x => φ (d.dist y x))) →
    radialMinimizers μ d φ = {p} := by
  let : MeasurableSpace X := cutBorelSpace d
  intro n c V μ ρ φ mass hr hf dec inc law fin
  have borel := cutBorelSpace_open_measurable d
  have proper : ∀ k, HasFiniteCutOpenSubcovers.{0,0} d (cutIntegerClosedBall d p k) :=
    fun k => compact p _ (ofBase_le_iff.mpr (by rw [Nat.cast_succ];exact add_nonneg (constructiveRational_natCast_nonnegative _) ConstructiveRational.zero_lt_fraction_one.le))
  apply symm_of_strictProfiles_cutBorelMetricSwaps em d p μ V.windows rfl ρ φ
    hr hf dec inc law ?_ ?_ fin
  · intro y ne
    obtain ⟨R⟩ := swap_of_local em compact length opp sy p y ne
    exact ⟨R,V.covariant R.equiv R.borel_measurable.1 R.isometry⟩
  · obtain ⟨z,hz⟩ := cutMeasureSupport_nonempty_of_proper d μ em borel p proper mass
    rcases em (z=p) with h|h
    · exact ball_positive em V μ borel hr dec law hz (Equiv.refl _)
        (fun _ _ => rfl) (fun _ e => e) h
    · obtain ⟨R⟩ := swap_of_local em compact length opp sy p z h
      exact ball_positive em V μ borel hr dec law hz R.equiv R.isometry
        R.borel_measurable.1 R.competitor


end PhiMeans.ChoiceFree.PHI1.Hausdorff

