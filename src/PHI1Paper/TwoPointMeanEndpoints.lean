module

public import PHI1Paper.TwoPointMeanInterval
public import PHI1Paper.HausdorffDistance

@[expose] public section

/-! # Canonical two-point endpoints and distance to the actual mean set -/
namespace PhiMeans.ChoiceFree.PHI1
open Set BracketedReal ExtendedCutIntegral PHI1ACFree.CompactAnalysis
set_option autoImplicit false
local notation "C" => CutReal
local notation "Q" => ConstructiveRational
private local instance : IsOrderedRing C := FiniteMeasurablePartition.cutOrderedRing
private local instance (priority := 2000) : IsOrderedRing Q :=
  BracketedReal.orderedRingOfStrictLinearOrder
private local instance (priority := 2000) : NoMaxOrder Q :=
  ⟨fun a => ⟨a+1,lt_add_of_pos_right a ConstructiveRational.zero_lt_fraction_one⟩⟩

theorem normalizedTwoPointMeanSet_nonempty (em : ∀ P : Prop, P ∨ ¬ P)
    (φ : C → C) (hφ : AdmissibleLoss φ) (L w : PositiveCut)
    (hw : HasPositiveLowerBound (1-w.1)) : (normalizedTwoPointMeanSet em L w hw φ).Nonempty := by
  obtain ⟨l,r,_,hlr,_,hSet⟩ := normalizedTwoPointMeanSet_is_interval em φ hφ L w hw
  exact ⟨l,hSet.symm ▸ (show l ∈ Icc l r from ⟨le_rfl,hlr⟩)⟩

def twoPointMeanLeft (em : ∀ P : Prop, P ∨ ¬ P) (φ : C → C) (hφ : AdmissibleLoss φ)
    (L w : PositiveCut) (hw : HasPositiveLowerBound (1-w.1)) : C :=
  pointSetDistance em cutDistanceData 0 (normalizedTwoPointMeanSet em L w hw φ)
    (normalizedTwoPointMeanSet_nonempty em φ hφ L w hw)

theorem twoPointMeanLeft_isLeast (em : ∀ P : Prop, P ∨ ¬ P)
    (φ : C → C) (hφ : AdmissibleLoss φ) (L w : PositiveCut)
    (hw : HasPositiveLowerBound (1-w.1)) :
    IsLeast (normalizedTwoPointMeanSet em L w hw φ) (twoPointMeanLeft em φ hφ L w hw) := by
  obtain ⟨l,r,hl,hlr,_,hSet⟩ := normalizedTwoPointMeanSet_is_interval em φ hφ L w hw
  have hlMem : l ∈ normalizedTwoPointMeanSet em L w hw φ := hSet.symm ▸ ⟨le_rfl,hlr⟩
  have hDist (t : C) (ht : 0 ≤ t) : cutDistanceData.dist (0 : C) t=t := by
    change cutAbs (0-t)=t
    rw [zero_sub,cutAbs_neg,twoPoint_abs_nonnegative ht]
  have hEq : twoPointMeanLeft em φ hφ L w hw=l := by
    apply BracketedReal.le_antisymm
    · exact (pointSetDistance_le em cutDistanceData 0 _
        (normalizedTwoPointMeanSet_nonempty em φ hφ L w hw) hlMem).trans_eq (hDist l hl)
    · apply (pointSetDistance_isGLB em cutDistanceData 0 _
        (normalizedTwoPointMeanSet_nonempty em φ hφ L w hw)).2
      rintro v ⟨t,ht,rfl⟩
      have hT : t ∈ Icc l r := hSet ▸ ht
      rw [hDist t (hl.trans hT.1)]
      exact hT.1
  rw [hEq]
  exact ⟨hlMem,fun t ht => (show t ∈ Icc l r from hSet ▸ ht).1⟩

def twoPointComplementWeight (w : PositiveCut) (hw : HasPositiveLowerBound (1-w.1)) : PositiveCut :=
  ⟨1-w.1,hw⟩

theorem twoPointComplementWeight_complement_positive (w : PositiveCut)
    (hw : HasPositiveLowerBound (1-w.1)) : HasPositiveLowerBound (1-(twoPointComplementWeight w hw).1) := by
  change HasPositiveLowerBound (1-(1-w.1))
  rw [show 1-(1-w.1)=w.1 by ring]
  exact w.2

theorem twoPointScalarArgmin_reflect (φ : C → C) (w L : C) {t : C}
    (ht : t ∈ twoPointScalarArgmin φ w L) : L-t ∈ twoPointScalarArgmin φ (1-w) L := by
  refine ⟨⟨sub_nonneg.mpr ht.1.2,sub_le_self _ ht.1.1⟩,fun s hs => ?_⟩
  have H := ht.2 (L-s) ⟨sub_nonneg.mpr hs.2,sub_le_self _ hs.1⟩
  unfold twoPointScalarCriterion at H ⊢
  rw [show L-(L-s)=s by ring] at H
  rw [show L-(L-t)=t by ring,show 1-(1-w)=w by ring]
  exact (show (1-w)*φ (L-t)+w*φ t = w*φ t+(1-w)*φ (L-t) by ring).trans_le
    (H.trans_eq (by ring))

theorem normalizedTwoPointMeanSet_reflect (em : ∀ P : Prop, P ∨ ¬ P)
    (φ : C → C) (hφ : AdmissibleLoss φ) (L w : PositiveCut)
    (hw : HasPositiveLowerBound (1-w.1)) {u : C}
    (hu : u ∈ normalizedTwoPointMeanSet em L w hw φ) :
    1-u ∈ normalizedTwoPointMeanSet em L (twoPointComplementWeight w hw)
      (twoPointComplementWeight_complement_positive w hw) φ := by
  rw [normalizedTwoPointMeanSet_eq_scalar_image em φ hφ L w hw] at hu
  obtain ⟨t,ht,rfl⟩ := hu
  rw [normalizedTwoPointMeanSet_eq_scalar_image em φ hφ L (twoPointComplementWeight w hw)
    (twoPointComplementWeight_complement_positive w hw)]
  refine ⟨L.1-t,twoPointScalarArgmin_reflect φ w.1 L.1 ht,?_⟩
  apply twoPoint_mul_cancel_eq L.2
  rw [sub_mul,one_mul,cutRatio_mul_cancel,cutRatio_mul_cancel]

theorem twoPointComplementWeight_double (w : PositiveCut)
    (hw : HasPositiveLowerBound (1-w.1)) :
    twoPointComplementWeight (twoPointComplementWeight w hw)
      (twoPointComplementWeight_complement_positive w hw)=w := by
  apply Subtype.ext
  change 1-(1-w.1)=w.1
  ring

theorem normalizedTwoPointMeanSet_congr_weight (em : ∀ P : Prop, P ∨ ¬ P)
    (φ : C → C) (L : PositiveCut) {w v : PositiveCut}
    (hw : HasPositiveLowerBound (1-w.1)) (hv : HasPositiveLowerBound (1-v.1))
    (h : w=v) : normalizedTwoPointMeanSet em L w hw φ =
      normalizedTwoPointMeanSet em L v hv φ := by
  cases h
  rfl

theorem normalizedTwoPointMeanSet_reflect_iff (em : ∀ P : Prop, P ∨ ¬ P)
    (φ : C → C) (hφ : AdmissibleLoss φ) (L w : PositiveCut)
    (hw : HasPositiveLowerBound (1-w.1)) (u : C) :
    u ∈ normalizedTwoPointMeanSet em L w hw φ ↔
      1-u ∈ normalizedTwoPointMeanSet em L (twoPointComplementWeight w hw)
        (twoPointComplementWeight_complement_positive w hw) φ := by
  constructor
  · exact normalizedTwoPointMeanSet_reflect em φ hφ L w hw
  · intro h
    have H := normalizedTwoPointMeanSet_reflect em φ hφ L (twoPointComplementWeight w hw)
      (twoPointComplementWeight_complement_positive w hw) h
    rw [normalizedTwoPointMeanSet_congr_weight em φ L _ hw
      (twoPointComplementWeight_double w hw)] at H
    simpa only [show 1-(1-u)=u by ring] using H

/-- Exact endpoint formula: the whole normalized mean interval is determined
by its least element for w and for the complementary weight 1-w. -/
theorem normalizedTwoPointMeanSet_endpoint_formula (em : ∀ P : Prop, P ∨ ¬ P)
    (φ : C → C) (hφ : AdmissibleLoss φ) (L w : PositiveCut)
    (hw : HasPositiveLowerBound (1-w.1)) :
    normalizedTwoPointMeanSet em L w hw φ =
      Icc (twoPointMeanLeft em φ hφ L w hw)
        (1-twoPointMeanLeft em φ hφ L (twoPointComplementWeight w hw)
          (twoPointComplementWeight_complement_positive w hw)) := by
  obtain ⟨l,r,_,hlr,_,hSet⟩ := normalizedTwoPointMeanSet_is_interval em φ hφ L w hw
  have hLeft := twoPointMeanLeft_isLeast em φ hφ L w hw
  have hSwap := twoPointMeanLeft_isLeast em φ hφ L (twoPointComplementWeight w hw)
    (twoPointComplementWeight_complement_positive w hw)
  have hL : twoPointMeanLeft em φ hφ L w hw=l := BracketedReal.le_antisymm
    (hLeft.2 (hSet.symm ▸ (show l ∈ Icc l r from ⟨le_rfl,hlr⟩)))
    (show l ≤ _ from (show _ ∈ Icc l r from hSet ▸ hLeft.1).1)
  have hRightMem := (normalizedTwoPointMeanSet_reflect_iff em φ hφ L w hw
    (1-twoPointMeanLeft em φ hφ L (twoPointComplementWeight w hw)
      (twoPointComplementWeight_complement_positive w hw))).mpr (by
        rw [show 1-(1-twoPointMeanLeft em φ hφ L (twoPointComplementWeight w hw)
          (twoPointComplementWeight_complement_positive w hw)) =
          twoPointMeanLeft em φ hφ L (twoPointComplementWeight w hw)
            (twoPointComplementWeight_complement_positive w hw) by ring]
        exact hSwap.1)
  have hR : 1-twoPointMeanLeft em φ hφ L (twoPointComplementWeight w hw)
      (twoPointComplementWeight_complement_positive w hw)=r := by
    apply BracketedReal.le_antisymm (show _ ≤ r from (show _ ∈ Icc l r from hSet ▸ hRightMem).2)
    have H := hSwap.2 (normalizedTwoPointMeanSet_reflect em φ hφ L w hw
      (hSet.symm ▸ (show r ∈ Icc l r from ⟨hlr,le_rfl⟩)))
    have H' := sub_le_sub_left H (1 : C)
    exact (show r=1-(1-r) by ring).trans_le H'
  rw [hL,hR]
  exact hSet

variable {X : Type*} [MeasurableSpace X]

theorem twoPointMetric_minimizers_nonempty (em : ∀ P : Prop, P ∨ ¬ P)
    (d : DistanceData C X) (hBorel : BorelCompatible d) (a b : X) (L : PositiveCut)
    (hL : d.dist a b=L.1) (hSplits : RealizesTwoPointSplits d a b L.1)
    (w : PositiveCut) (hw : HasPositiveLowerBound (1-w.1)) (φ : C → C) (hφ : AdmissibleLoss φ) :
    (PhiMeans.ChoiceFree.ExtendedCutIntegral.radialMinimizers (twoPointMetricMeasure em a b w hw) d φ).Nonempty := by
  have H := (twoPointMeanLeft_isLeast em φ hφ L w hw).1
  rw [← twoPointMetric_normalized_mean_set em d hBorel a b L hL hSplits w hw φ hφ] at H
  obtain ⟨x,hx,_⟩ := H
  exact ⟨x,hx⟩

/-- The least normalized mean coordinate is exactly the metric distance
from a to the full ambient mean set, divided by d(a,b). -/
theorem twoPointMeanLeft_eq_normalized_distance (em : ∀ P : Prop, P ∨ ¬ P)
    (d : DistanceData C X) (hBorel : BorelCompatible d) (a b : X) (L : PositiveCut)
    (hL : d.dist a b=L.1) (hSplits : RealizesTwoPointSplits d a b L.1)
    (w : PositiveCut) (hw : HasPositiveLowerBound (1-w.1)) (φ : C → C) (hφ : AdmissibleLoss φ) :
    twoPointMeanLeft em φ hφ L w hw =
      cutRatio (pointSetDistance em d a (PhiMeans.ChoiceFree.ExtendedCutIntegral.radialMinimizers (twoPointMetricMeasure em a b w hw) d φ)
        (twoPointMetric_minimizers_nonempty em d hBorel a b L hL hSplits w hw φ hφ)) L.1 L.2 := by
  let M := PhiMeans.ChoiceFree.ExtendedCutIntegral.radialMinimizers (twoPointMetricMeasure em a b w hw) d φ
  let hNe := twoPointMetric_minimizers_nonempty em d hBorel a b L hL hSplits w hw φ hφ
  let l := twoPointMeanLeft em φ hφ L w hw
  have hLeast := twoPointMeanLeft_isLeast em φ hφ L w hw
  have hImage := twoPointMetric_normalized_mean_set em d hBorel a b L hL hSplits w hw φ hφ
  have hLower (x : X) (hx : x ∈ M) : l*L.1 ≤ d.dist a x := by
    have H := hLeast.2 (hImage ▸ (show cutRatio (d.dist x a) L.1 L.2 ∈
      normalizedMetricTwoPointMeanSet em d a b L w hw φ from ⟨x,hx,rfl⟩))
    have H' := mul_le_mul_of_nonneg_right H L.2.nonneg
    rw [cutRatio_mul_cancel,d.symmetric x a] at H'
    exact H'
  have hMember : l ∈ normalizedMetricTwoPointMeanSet em d a b L w hw φ := hImage.symm ▸ hLeast.1
  obtain ⟨x,hx,hX⟩ := hMember
  have hExact : d.dist a x=l*L.1 := by
    rw [hX,cutRatio_mul_cancel,d.symmetric a x]
  have hDist : pointSetDistance em d a M hNe=l*L.1 := by
    apply BracketedReal.le_antisymm ((pointSetDistance_le em d a M hNe hx).trans_eq hExact)
    apply (pointSetDistance_isGLB em d a M hNe).2
    rintro v ⟨y,hy,rfl⟩
    exact hLower y hy
  change l=cutRatio (pointSetDistance em d a M hNe) L.1 L.2
  rw [hDist]
  apply twoPoint_mul_cancel_eq L.2
  rw [cutRatio_mul_cancel]

end PhiMeans.ChoiceFree.PHI1
