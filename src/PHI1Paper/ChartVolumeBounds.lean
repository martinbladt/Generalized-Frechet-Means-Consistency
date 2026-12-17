module
public import PHI1Paper.BisectorBallVolume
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


open SquareIndexing Lee.Constructive.CountableCoding
open PHI1Paper.CutUniqueValue
variable {q : X} {c s t L : C}

variable [MeasurableSpace X] (V : BorelBounds X)

/-- The chart is used only on the indicated neighborhood. A local bound
on coordinate-box masses suffices even for nonconstant densities. -/
def ChartGrowth (d : DistanceData C X) (V : BorelBounds X) (n : ℕ) :=
  ∀ x, ∃ (R : Q) (L J : C) (F : X → Tangent n), 0<R ∧ 0<L ∧ 0<J ∧
    (∀ y z, d.dist x y≤ofBase R → d.dist x z≤ofBase R →
      norm (F y-F z)≤L*d.dist y z) ∧
    ∀ (u : Tangent n) (r : C), 0≤r → ∀ E : Set X, ∀ h : MeasurableSet E,
      (∀ y∈E, d.dist x y≤ofBase R ∧ ∀ i, cutAbs (u i-F y i)≤r) →
      AtMost (V.mass E h) (J*(r+r)^n)

include em in
theorem ChartGrowth.ball (growth : ChartGrowth d V n) : LocalBallGrowth d V n := by
  intro x
  obtain ⟨R,L,J,F,hR,hL,hJ,lip,g⟩ := growth x
  obtain ⟨s,hs,e⟩ := UniformSimpleApproximation.exists_rational_half hR
  refine ⟨s,J*(L+L)^n,hs,CutScalars.product_positive em _ _ hJ
    (cost_pos em n (add_pos hL hL)),?_⟩
  intro y hy t pt st h
  have ty : d.dist x y≤ofBase R := hy.trans (ofBase_le_iff.mpr
    ((le_add_of_nonneg_right hs.le).trans_eq e))
  have p : 0≤ofBase t := ofBase_le_iff.mpr pt
  have bound : ∀ z, d.dist y z≤ofBase t → d.dist x z≤ofBase R := by
    intro z hz
    rw [←e,ofBase_add]
    exact (d.triangle x y z).trans (BracketedReal.add_le_add hy (hz.trans (ofBase_le_iff.mpr st)))
  rw [mul_assoc,←mul_pow,add_mul]
  refine g (F y) _ (mul_nonneg hL.le p) _ h ?_
  intro z hz
  have l := bound z hz
  refine ⟨l,fun i => ?_⟩
  exact (PHI1Paper.FiniteCoordinateCompactness.cutAbs_coordinate_le_norm (F y-F z) i).trans
    ((lip y z ty l).trans (mul_le_mul_of_nonneg_left hz hL.le))

include em in
theorem bisector_chart_volume (borel : CutBorelMeasurable d)
    (a : NormalAtlas d n) (length : LengthConverse.Intrinsic d)
    (growth : ChartGrowth d V n) (ne : p≠q) :
    ∃ m : MeasurableSet (bisector d p q), V.mass _ m=some 0 :=
  bisector_local_volume em V borel a length (ChartGrowth.ball em V growth) ne

include em in
theorem bisector_chart_law (borel : CutBorelMeasurable d)
    (a : NormalAtlas d n) (length : LengthConverse.Intrinsic d)
    (μ : CutMeasure X) (growth : ChartGrowth d (fromFinite em μ) n) (ne : p≠q) :
    μ.value _ (bisector_measurable em borel p q)=0 := by
  obtain ⟨_,h⟩ := bisector_chart_volume em _ borel a length growth ne
  exact Option.some.inj h

omit [MeasurableSpace X] in
include em in
theorem bisector_lipschitz_image {Y : Type} (D : DistanceData C Y)
    (a : NormalAtlas d n) (length : LengthConverse.Intrinsic d) (ne : p≠q)
    (hc : 0≤c) {E : Set X} (sub : E ⊆ bisector d p q) (F : X → Y) (hL : 0<L)
    (lip : ∀ x∈E, ∀ y∈E, D.dist (F x) (F y)≤L*d.dist x y)
    (δ b : C) (hδ : 0<δ) (hb : 0<b) : Budget D n c (F '' E) δ b := by
  obtain ⟨t,ht,eq⟩ := divide_pos em hL hδ
  obtain ⟨s,hs,eb⟩ := divide_pos em (cost_pos em n hL) hb
  obtain ⟨U,r,o,v,k,g,l⟩ := (bisector_outer_zero em a length ne hc).2.1 t s ht hs
  have j : Budget d n c E t s := ⟨U,r,o,fun x h => v x (sub h),k,g,l⟩
  rw [←eq,←eb]
  exact budget_image hL.le F (fun _ hx => hx) lip j


end PhiMeans.ChoiceFree.PHI1.Hausdorff
