module

public import PHI1Paper.TwoPointMeanEndpoints

@[expose] public section

/-! # Distance-only characterization on one unbounded geodesic space

The input geodesic hypothesis is pointwise existential. Neither a family
of geodesics nor a family of pairs realizing all distances is selected.
-/
namespace PhiMeans.ChoiceFree.PHI1
open Set BracketedReal
set_option autoImplicit false
local notation "C" => CutReal
private local instance : IsOrderedRing C := FiniteMeasurablePartition.cutOrderedRing

def ActualTwoPointLeftScaleInvariant (em : ∀ P : Prop, P ∨ ¬ P)
    (φ : C → C) (hφ : AdmissibleLoss φ) : Prop :=
  ∀ (w : PositiveCut) (hw : HasPositiveLowerBound (1-w.1)) (L K : PositiveCut),
    twoPointMeanLeft em φ hφ L w hw=twoPointMeanLeft em φ hφ K w hw

theorem actualTwoPointScaleInvariant_iff_left (em : ∀ P : Prop, P ∨ ¬ P)
    (φ : C → C) (hφ : AdmissibleLoss φ) :
    ActualTwoPointScaleInvariant em φ ↔ ActualTwoPointLeftScaleInvariant em φ hφ := by
  constructor
  · intro h w hw L K
    have hL := twoPointMeanLeft_isLeast em φ hφ L w hw
    have hK := twoPointMeanLeft_isLeast em φ hφ K w hw
    rw [h w hw L K] at hL
    exact BracketedReal.le_antisymm (hL.2 hK.1) (hK.2 hL.1)
  · intro h w hw L K
    rw [normalizedTwoPointMeanSet_endpoint_formula em φ hφ L w hw,
      normalizedTwoPointMeanSet_endpoint_formula em φ hφ K w hw,
      h w hw L K,
      h (twoPointComplementWeight w hw) (twoPointComplementWeight_complement_positive w hw) L K]

theorem twoPoint_left_scale_invariance (em : ∀ P : Prop, P ∨ ¬ P)
    (φ : C → C) (hφ : AdmissibleLoss φ) :
    ActualTwoPointLeftScaleInvariant em φ hφ ↔ ∃ (c p : C), HasPositiveLowerBound c ∧
      ∃ hp : 1 ≤ p, ∀ t : C, 0 ≤ t → φ t=c*cutNonnegativePower p hp t := by
  rw [← actualTwoPointScaleInvariant_iff_left em φ hφ]
  exact twoPoint_scale_invariance em hφ

variable {X : Type*}

def CutUnboundedDiameter (d : DistanceData C X) : Prop :=
  ∀ R : PositiveCut, ∃ a b : X, R.1 ≤ d.dist a b

def HasCutIntervalGeodesics (d : DistanceData C X) : Prop :=
  ∀ (a b : X) (L : PositiveCut), d.dist a b=L.1 →
    ∃ γ : TwoPointInterval L.1 → X, IsCutIntervalGeodesic d a b L γ

def RealizesAllPositiveSplits (d : DistanceData C X) : Prop :=
  ∀ L : PositiveCut, ∃ a b : X, d.dist a b=L.1 ∧ RealizesTwoPointSplits d a b L.1

/-- An unbounded geodesic space realizes every positive distance, with all
splits of each resulting pair. This is an existence theorem in Prop. -/
theorem unbounded_geodesic_realizes_every_distance (d : DistanceData C X)
    (hUnbounded : CutUnboundedDiameter d) (hGeodesic : HasCutIntervalGeodesics d) :
    RealizesAllPositiveSplits d := by
  intro L
  obtain ⟨a,b,hL⟩ := hUnbounded L
  let K : PositiveCut := ⟨d.dist a b,L.2.mono hL⟩
  obtain ⟨γ,hγ⟩ := hGeodesic a b K rfl
  obtain ⟨z,hz,_⟩ := intervalGeodesic_realizes_splits d a b K hγ ⟨L.1,L.2.nonneg,hL⟩
  have hAZ : d.dist a z=L.1 := (d.symmetric a z).trans hz
  obtain ⟨η,hη⟩ := hGeodesic a z L hAZ
  exact ⟨a,z,hAZ,intervalGeodesic_realizes_splits d a z L hη⟩

variable [MeasurableSpace X]

/-- The actual normalized metric distance from an endpoint to the entire
two-point mean set, with nonemptiness proved rather than supplied. -/
def metricTwoPointMeanDistance (em : ∀ P : Prop, P ∨ ¬ P)
    (d : DistanceData C X) (hBorel : BorelCompatible d)
    (a b : X) (L : PositiveCut) (hL : d.dist a b=L.1)
    (hSplits : RealizesTwoPointSplits d a b L.1)
    (w : PositiveCut) (hw : HasPositiveLowerBound (1-w.1))
    (φ : C → C) (hφ : AdmissibleLoss φ) : C :=
  cutRatio (pointSetDistance em d a
    (PhiMeans.ChoiceFree.ExtendedCutIntegral.radialMinimizers (twoPointMetricMeasure em a b w hw) d φ)
    (twoPointMetric_minimizers_nonempty em d hBorel a b L hL hSplits w hw φ hφ)) L.1 L.2

theorem metricTwoPointMeanDistance_eq_left (em : ∀ P : Prop, P ∨ ¬ P)
    (d : DistanceData C X) (hBorel : BorelCompatible d)
    (a b : X) (L : PositiveCut) (hL : d.dist a b=L.1)
    (hSplits : RealizesTwoPointSplits d a b L.1)
    (w : PositiveCut) (hw : HasPositiveLowerBound (1-w.1))
    (φ : C → C) (hφ : AdmissibleLoss φ) :
    metricTwoPointMeanDistance em d hBorel a b L hL hSplits w hw φ hφ=
      twoPointMeanLeft em φ hφ L w hw :=
  (twoPointMeanLeft_eq_normalized_distance em d hBorel a b L hL hSplits w hw φ hφ).symm

def MetricTwoPointDistanceScaleInvariant (em : ∀ P : Prop, P ∨ ¬ P)
    (d : DistanceData C X) (hBorel : BorelCompatible d)
    (φ : C → C) (hφ : AdmissibleLoss φ) : Prop :=
  ∀ (w : PositiveCut) (hw : HasPositiveLowerBound (1-w.1))
    (a b : X) (L : PositiveCut) (hL : d.dist a b=L.1)
    (hSplits : RealizesTwoPointSplits d a b L.1)
    (a' b' : X) (K : PositiveCut) (hK : d.dist a' b'=K.1)
    (hSplits' : RealizesTwoPointSplits d a' b' K.1),
    metricTwoPointMeanDistance em d hBorel a b L hL hSplits w hw φ hφ=
      metricTwoPointMeanDistance em d hBorel a' b' K hK hSplits' w hw φ hφ

theorem metricTwoPointDistanceScaleInvariant_iff_left (em : ∀ P : Prop, P ∨ ¬ P)
    (d : DistanceData C X) (hBorel : BorelCompatible d)
    (hAll : RealizesAllPositiveSplits d) (φ : C → C) (hφ : AdmissibleLoss φ) :
    MetricTwoPointDistanceScaleInvariant em d hBorel φ hφ ↔
      ActualTwoPointLeftScaleInvariant em φ hφ := by
  constructor
  · intro h w hw L K
    obtain ⟨a,b,hL,hSplits⟩ := hAll L
    obtain ⟨a',b',hK,hSplits'⟩ := hAll K
    have H := h w hw a b L hL hSplits a' b' K hK hSplits'
    rwa [metricTwoPointMeanDistance_eq_left,metricTwoPointMeanDistance_eq_left] at H
  · intro h w hw a b L hL hSplits a' b' K hK hSplits'
    rw [metricTwoPointMeanDistance_eq_left,metricTwoPointMeanDistance_eq_left]
    exact h w hw L K

/-- One unbounded geodesic space suffices to detect exactly the power losses
using normalized endpoint distance to the entire actual mean set. -/
theorem unbounded_geodesic_distance_test_iff_power (em : ∀ P : Prop, P ∨ ¬ P)
    (d : DistanceData C X) (hBorel : BorelCompatible d)
    (hUnbounded : CutUnboundedDiameter d) (hGeodesic : HasCutIntervalGeodesics d)
    (φ : C → C) (hφ : AdmissibleLoss φ) :
    MetricTwoPointDistanceScaleInvariant em d hBorel φ hφ ↔
      ∃ (c p : C), HasPositiveLowerBound c ∧
        ∃ hp : 1 ≤ p, ∀ t : C, 0 ≤ t → φ t=c*cutNonnegativePower p hp t := by
  rw [metricTwoPointDistanceScaleInvariant_iff_left em d hBorel
    (unbounded_geodesic_realizes_every_distance d hUnbounded hGeodesic) φ hφ]
  exact twoPoint_left_scale_invariance em φ hφ

end PhiMeans.ChoiceFree.PHI1
