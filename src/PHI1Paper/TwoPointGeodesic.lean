module

public import PHI1Paper.TwoPointScaleInvariance
public import PHI1Paper.EmpiricalMeasure

@[expose] public section

/-! # Two-point means in an actual metric space with a supplied segment

Only pointwise existence of distance splits is needed. A single supplied
isometric interval segment implies that hypothesis. No segment or point
is selected simultaneously for a family of endpoint pairs.
-/
namespace PhiMeans.ChoiceFree.PHI1
open Set BracketedReal ExtendedCutIntegral
set_option autoImplicit false
local notation "C" => CutReal
local notation "Q" => ConstructiveRational
private local instance : IsOrderedRing C := FiniteMeasurablePartition.cutOrderedRing
private local instance (priority := 2000) : IsOrderedRing Q :=
  BracketedReal.orderedRingOfStrictLinearOrder
private local instance (priority := 2000) : NoMaxOrder Q :=
  ⟨fun a => ⟨a+1,lt_add_of_pos_right a ConstructiveRational.zero_lt_fraction_one⟩⟩

theorem twoPoint_mul_cancel_eq {a b T : C} (hT : HasPositiveLowerBound T)
    (h : a*T=b*T) : a=b :=
  BracketedReal.le_antisymm (le_of_cut_mul_le_mul_right hT h.le)
    (le_of_cut_mul_le_mul_right hT h.ge)

theorem twoPoint_positive_not_nonpositive {t : C} (ht : HasPositiveLowerBound t)
    (h : t ≤ 0) : False := by
  obtain ⟨r,hr,hR⟩ := ht
  exact (not_le_of_gt hr) (ofBase_le_iff.mp ((ofBase_le_of_lower hR).trans h))

/-- Radial contraction of any triangle to an exact split of its base.
If the triangle inequality is strict and both sides are positive,
both side lengths decrease by a positive amount. -/
theorem twoPoint_projected_split (L : PositiveCut) (r s : C)
    (hr : 0 ≤ r) (hs : 0 ≤ s) (hTriangle : L.1 ≤ r+s) :
    ∃ t : TwoPointInterval L.1,
      t.1 ≤ r ∧ L.1-t.1 ≤ s ∧
      (HasPositiveLowerBound (r+s-L.1) → HasPositiveLowerBound r → HasPositiveLowerBound s →
        HasPositiveLowerBound (r-t.1) ∧ HasPositiveLowerBound (s-(L.1-t.1))) := by
  have hT : HasPositiveLowerBound (r+s) := L.2.mono hTriangle
  let t := cutRatio (L.1*r) (r+s) hT
  let u := cutRatio (L.1*s) (r+s) hT
  have ht0 : 0 ≤ t := mul_nonneg (mul_nonneg L.2.nonneg hr)
    (reciprocalPositive_hasPositiveLowerBound hT).nonneg
  have hu0 : 0 ≤ u := mul_nonneg (mul_nonneg L.2.nonneg hs)
    (reciprocalPositive_hasPositiveLowerBound hT).nonneg
  have htMul : t*(r+s)=L.1*r := cutRatio_mul_cancel _ _ hT
  have huMul : u*(r+s)=L.1*s := cutRatio_mul_cancel _ _ hT
  have hSum : t+u=L.1 := by
    apply twoPoint_mul_cancel_eq hT
    rw [add_mul,htMul,huMul]
    ring
  have htL : t ≤ L.1 := (le_add_of_nonneg_right hu0).trans_eq hSum
  have hResidue : L.1-t=u := by rw [← hSum]; ring
  have htr : t ≤ r := by
    apply le_of_cut_mul_le_mul_right hT
    rw [htMul]
    exact (mul_le_mul_of_nonneg_right hTriangle hr).trans_eq (_root_.mul_comm _ _)
  have hus : u ≤ s := by
    apply le_of_cut_mul_le_mul_right hT
    rw [huMul]
    exact (mul_le_mul_of_nonneg_right hTriangle hs).trans_eq (_root_.mul_comm _ _)
  refine ⟨⟨t,ht0,htL⟩,htr,hResidue ▸ hus,fun hEx hrP hsP => ?_⟩
  have hGapR : r-t = cutRatio (r*(r+s-L.1)) (r+s) hT := by
    apply twoPoint_mul_cancel_eq hT
    rw [cutRatio_mul_cancel,sub_mul,htMul]
    ring
  have hGapS : s-u = cutRatio (s*(r+s-L.1)) (r+s) hT := by
    apply twoPoint_mul_cancel_eq hT
    rw [cutRatio_mul_cancel,sub_mul,huMul]
    ring
  constructor
  · change HasPositiveLowerBound (r-t)
    rw [hGapR]
    exact cutRatio_positive (hasPositiveLowerBound_mul hrP hEx) hT
  · change HasPositiveLowerBound (s-(L.1-t))
    rw [hResidue,hGapS]
    exact cutRatio_positive (hasPositiveLowerBound_mul hsP hEx) hT

variable {X : Type*}

def RealizesTwoPointSplits (d : DistanceData C X) (a b : X) (L : C) : Prop :=
  ∀ t : TwoPointInterval L, ∃ z : X, d.dist z a=t.1 ∧ d.dist z b=L-t.1

def IsCutIntervalGeodesic (d : DistanceData C X) (a b : X) (L : PositiveCut)
    (γ : TwoPointInterval L.1 → X) : Prop :=
  γ (twoPointLeft L)=a ∧ γ (twoPointRight L)=b ∧
    ∀ s t, d.dist (γ s) (γ t)=(twoPointIntervalMetric L.1).dist s t

theorem intervalGeodesic_realizes_splits (d : DistanceData C X) (a b : X) (L : PositiveCut)
    {γ : TwoPointInterval L.1 → X} (hγ : IsCutIntervalGeodesic d a b L γ) :
    RealizesTwoPointSplits d a b L.1 := by
  intro t
  refine ⟨γ t,?_,?_⟩
  · rw [← hγ.1,hγ.2.2,twoPointInterval_dist_left]
  · rw [← hγ.2.1,hγ.2.2,twoPointInterval_dist_right]

variable [MeasurableSpace X]

def twoPointMetricMeasure (em : ∀ P : Prop, P ∨ ¬ P) (a b : X) (w : PositiveCut)
    (hw : HasPositiveLowerBound (1-w.1)) : CutMeasure X :=
  cutFiniteAtomicMeasure em [(a,⟨w.1,w.2.nonneg⟩),(b,⟨1-w.1,hw.nonneg⟩)]

theorem twoPointMetricMeasure_total (em : ∀ P : Prop, P ∨ ¬ P) (a b : X)
    (w : PositiveCut) (hw : HasPositiveLowerBound (1-w.1)) :
    (twoPointMetricMeasure em a b w hw).total=1 := by
  rw [twoPointMetricMeasure,cutFiniteAtomicMeasure_total]
  change w.1+(1-w.1+0)=1
  ring

def twoPointMetricCriterion (d : DistanceData C X) (a b : X) (w : C) (φ : C → C) (x : X) : C :=
  w*φ (d.dist x a)+(1-w)*φ (d.dist x b)

theorem twoPointMetric_objective (em : ∀ P : Prop, P ∨ ¬ P)
    (d : DistanceData C X) (hBorel : BorelCompatible d) (a b : X)
    (w : PositiveCut) (hw : HasPositiveLowerBound (1-w.1))
    (φ : C → C) (hφ : ∀ t, 0 ≤ t → 0 ≤ φ t) (x : X) :
    radialObjective (twoPointMetricMeasure em a b w hw) d φ x =
      {r : Q | (twoPointMetricCriterion d a b w.1 φ x).lower r} := by
  unfold radialObjective twoPointMetricMeasure
  rw [lowerIntegral_cutFiniteAtomicMeasure em _
    (fun atom _ => borelCompatible_singleton em d hBorel atom.1) _
    (fun y => hφ _ (d.nonnegative x y))]
  change {r : Q | (w.1*φ (d.dist x a)+((1-w.1)*φ (d.dist x b)+0)).lower r} = _
  rw [_root_.add_zero]
  rfl

theorem twoPointMetric_minimizer_iff_criterion (em : ∀ P : Prop, P ∨ ¬ P)
    (d : DistanceData C X) (hBorel : BorelCompatible d) (a b : X)
    (w : PositiveCut) (hw : HasPositiveLowerBound (1-w.1))
    (φ : C → C) (hφ : ∀ t, 0 ≤ t → 0 ≤ φ t) (x : X) :
    x ∈ radialMinimizers (twoPointMetricMeasure em a b w hw) d φ ↔
      ∀ y, twoPointMetricCriterion d a b w.1 φ x ≤ twoPointMetricCriterion d a b w.1 φ y := by
  constructor
  · intro h y
    have H := h y
    rw [twoPointMetric_objective em d hBorel a b w hw φ hφ,
      twoPointMetric_objective em d hBorel a b w hw φ hφ] at H
    exact H
  · intro h y
    rw [twoPointMetric_objective em d hBorel a b w hw φ hφ,
      twoPointMetric_objective em d hBorel a b w hw φ hφ]
    exact h y

theorem positive_sides_of_strict_triangle (em : ∀ P : Prop, P ∨ ¬ P)
    (d : DistanceData C X) (a b x : X) (L : C) (hL : d.dist a b=L)
    (hEx : HasPositiveLowerBound (d.dist x a+d.dist x b-L)) :
    HasPositiveLowerBound (d.dist x a) ∧ HasPositiveLowerBound (d.dist x b) := by
  constructor
  · rcases em (HasPositiveLowerBound (d.dist x a)) with h | h
    · exact h
    · have hZero := BracketedReal.le_antisymm (cut_le_zero_of_not_hasPositiveLowerBound h) (d.nonnegative x a)
      have hX := (d.eq_zero_iff x a).mp hZero
      subst x
      rw [(d.eq_zero_iff a a).mpr rfl,hL,_root_.zero_add,sub_self] at hEx
      exact (twoPoint_positive_not_nonpositive hEx le_rfl).elim
  · rcases em (HasPositiveLowerBound (d.dist x b)) with h | h
    · exact h
    · have hZero := BracketedReal.le_antisymm (cut_le_zero_of_not_hasPositiveLowerBound h) (d.nonnegative x b)
      have hX := (d.eq_zero_iff x b).mp hZero
      subst x
      rw [(d.eq_zero_iff b b).mpr rfl,_root_.add_zero,d.symmetric b a,hL,sub_self] at hEx
      exact (twoPoint_positive_not_nonpositive hEx le_rfl).elim

/-- A mean has no excess in the triangle inequality: a contracted split
would strictly improve both losses if the sum of its distances exceeded L. -/
theorem twoPointMetric_minimizer_distance_sum (em : ∀ P : Prop, P ∨ ¬ P)
    (d : DistanceData C X) (hBorel : BorelCompatible d) (a b : X) (L : PositiveCut)
    (hL : d.dist a b=L.1) (hSplits : RealizesTwoPointSplits d a b L.1)
    (w : PositiveCut) (hw : HasPositiveLowerBound (1-w.1))
    (φ : C → C) (hφ : AdmissibleLoss φ) (x : X)
    (hx : x ∈ radialMinimizers (twoPointMetricMeasure em a b w hw) d φ) :
    d.dist x a+d.dist x b=L.1 := by
  have hTri : L.1 ≤ d.dist x a+d.dist x b := by
    rw [← hL,d.symmetric x a]
    exact d.triangle a x b
  apply BracketedReal.le_antisymm _ hTri
  apply sub_nonpos.mp
  apply cut_le_zero_of_not_hasPositiveLowerBound
  intro hEx
  obtain ⟨hr,hs⟩ := positive_sides_of_strict_triangle em d a b x L.1 hL hEx
  obtain ⟨t,htr,hts,hStrict⟩ := twoPoint_projected_split L (d.dist x a) (d.dist x b)
    (d.nonnegative x a) (d.nonnegative x b) hTri
  obtain ⟨z,hza,hzb⟩ := hSplits t
  obtain ⟨hRa,hRb⟩ := hStrict hEx hr hs
  have hA := hφ.strictlyIncreasing t.1 (d.dist x a) t.2.1 hRa
  have hB := hφ.strictlyIncreasing (L.1-t.1) (d.dist x b) (sub_nonneg.mpr t.2.2) hRb
  have hWA := hasPositiveLowerBound_mul w.2 hA
  have hWB := hasPositiveLowerBound_mul hw hB
  have hGap := hWA.mono (le_add_of_nonneg_right hWB.nonneg)
  have H := (twoPointMetric_minimizer_iff_criterion em d hBorel a b w hw φ hφ.nonnegative x).mp hx z
  unfold twoPointMetricCriterion at H
  rw [hza,hzb] at H
  apply twoPoint_positive_not_nonpositive hGap
  exact (show w.1*(φ (d.dist x a)-φ t.1)+(1-w.1)*(φ (d.dist x b)-φ (L.1-t.1)) =
    (w.1*φ (d.dist x a)+(1-w.1)*φ (d.dist x b))-
      (w.1*φ t.1+(1-w.1)*φ (L.1-t.1)) by ring).trans_le (sub_nonpos.mpr H)

/-- Exact criterion for every point of the ambient metric space, not
just points on the supplied segment. -/
theorem twoPointMetric_minimizer_iff_location (em : ∀ P : Prop, P ∨ ¬ P)
    (d : DistanceData C X) (hBorel : BorelCompatible d) (a b : X) (L : PositiveCut)
    (hL : d.dist a b=L.1) (hSplits : RealizesTwoPointSplits d a b L.1)
    (w : PositiveCut) (hw : HasPositiveLowerBound (1-w.1))
    (φ : C → C) (hφ : AdmissibleLoss φ) (x : X) :
    x ∈ radialMinimizers (twoPointMetricMeasure em a b w hw) d φ ↔
      d.dist x a+d.dist x b=L.1 ∧
      IsCutTwoPointLocation φ w.1 (d.dist x a) (d.dist x b) := by
  constructor
  · intro hx
    have hSum := twoPointMetric_minimizer_distance_sum em d hBorel a b L hL hSplits w hw φ hφ x hx
    refine ⟨hSum,fun t ht htSum => ?_⟩
    obtain ⟨z,hza,hzb⟩ := hSplits ⟨t,ht,hSum ▸ htSum⟩
    have H := (twoPointMetric_minimizer_iff_criterion em d hBorel a b w hw φ hφ.nonnegative x).mp hx z
    unfold twoPointMetricCriterion at H
    rw [hza,hzb] at H
    rw [hSum]
    exact H
  · rintro ⟨hSum,hLoc⟩
    apply (twoPointMetric_minimizer_iff_criterion em d hBorel a b w hw φ hφ.nonnegative x).mpr
    intro y
    have hTri : L.1 ≤ d.dist y a+d.dist y b := by
      rw [← hL,d.symmetric y a]
      exact d.triangle a y b
    obtain ⟨t,htr,hts,_⟩ := twoPoint_projected_split L (d.dist y a) (d.dist y b)
      (d.nonnegative y a) (d.nonnegative y b) hTri
    have H := hLoc t.1 t.2.1 (hSum.symm ▸ t.2.2)
    rw [hSum] at H
    exact H.trans (BracketedReal.add_le_add
      (mul_le_mul_of_nonneg_left (hφ.monotone em _ _ t.2.1 htr) w.2.nonneg)
      (mul_le_mul_of_nonneg_left (hφ.monotone em _ _ (sub_nonneg.mpr t.2.2) hts) hw.nonneg))

def normalizedMetricTwoPointMeanSet (em : ∀ P : Prop, P ∨ ¬ P)
    (d : DistanceData C X) (a b : X) (L w : PositiveCut)
    (hw : HasPositiveLowerBound (1-w.1)) (φ : C → C) : Set C :=
  {u | ∃ x : X,
    x ∈ radialMinimizers (twoPointMetricMeasure em a b w hw) d φ ∧
      u=cutRatio (d.dist x a) L.1 L.2}

/-- The full normalized distance image of the actual ambient-space mean
set equals the interval model A_phi(w,L). Points on other minimizing
segments and all ambient competitors are included. -/
theorem twoPointMetric_normalized_mean_set (em : ∀ P : Prop, P ∨ ¬ P)
    (d : DistanceData C X) (hBorel : BorelCompatible d) (a b : X) (L : PositiveCut)
    (hL : d.dist a b=L.1) (hSplits : RealizesTwoPointSplits d a b L.1)
    (w : PositiveCut) (hw : HasPositiveLowerBound (1-w.1))
    (φ : C → C) (hφ : AdmissibleLoss φ) :
    normalizedMetricTwoPointMeanSet em d a b L w hw φ =
      normalizedTwoPointMeanSet em L w hw φ := by
  ext u
  constructor
  · rintro ⟨x,hx,hU⟩
    obtain ⟨hSum,hLoc⟩ := (twoPointMetric_minimizer_iff_location em d hBorel a b L
      hL hSplits w hw φ hφ x).mp hx
    have hXA : d.dist x a ≤ L.1 :=
      (le_add_of_nonneg_right (d.nonnegative x b)).trans_eq hSum
    let t : TwoPointInterval L.1 := ⟨d.dist x a,d.nonnegative x a,hXA⟩
    have hRest : L.1-t.1=d.dist x b := by
      change L.1-d.dist x a=d.dist x b
      rw [← hSum]
      ring
    refine ⟨t,?_,hU⟩
    apply (twoPointInterval_mem_iff_location em L w hw φ hφ.nonnegative t).mpr
    rw [hRest]
    exact hLoc
  · rintro ⟨t,ht,hU⟩
    have hLoc := (twoPointInterval_mem_iff_location em L w hw φ hφ.nonnegative t).mp ht
    obtain ⟨x,hxa,hxb⟩ := hSplits t
    refine ⟨x,?_,?_⟩
    · apply (twoPointMetric_minimizer_iff_location em d hBorel a b L hL hSplits w hw φ hφ x).mpr
      rw [hxa,hxb]
      exact ⟨by ring,hLoc⟩
    · rwa [hxa]

omit [MeasurableSpace X] in
theorem intervalGeodesic_endpoint_distance (d : DistanceData C X) (a b : X) (L : PositiveCut)
    {γ : TwoPointInterval L.1 → X} (hγ : IsCutIntervalGeodesic d a b L γ) :
    d.dist a b=L.1 := by
  rw [← hγ.1,← hγ.2.1,hγ.2.2,twoPointInterval_dist_right]
  change L.1-0=L.1
  rw [sub_zero]

/-- Geodesic-space specialization: existential availability of one
minimizing segment suffices, with no arbitrary geodesic-selection map. -/
theorem geodesic_twoPoint_normalized_mean_set (em : ∀ P : Prop, P ∨ ¬ P)
    (d : DistanceData C X) (hBorel : BorelCompatible d) (a b : X) (L : PositiveCut)
    (hGeodesic : ∃ γ : TwoPointInterval L.1 → X, IsCutIntervalGeodesic d a b L γ)
    (w : PositiveCut) (hw : HasPositiveLowerBound (1-w.1))
    (φ : C → C) (hφ : AdmissibleLoss φ) :
    normalizedMetricTwoPointMeanSet em d a b L w hw φ =
      normalizedTwoPointMeanSet em L w hw φ := by
  obtain ⟨γ,hγ⟩ := hGeodesic
  exact twoPointMetric_normalized_mean_set em d hBorel a b L
    (intervalGeodesic_endpoint_distance d a b L hγ)
    (intervalGeodesic_realizes_splits d a b L hγ) w hw φ hφ

end PhiMeans.ChoiceFree.PHI1
