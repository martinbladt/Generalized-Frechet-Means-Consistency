module

public import PHI1Paper.CompactFiniteValueLaw
public import PHI1Paper.RadialRegularity
public import PHI1Paper.Native.ChoiceFreeCutBorelRadialObservables

@[expose] public section

/-! # The radial compact Glivenko--Cantelli theorem

The integrable parameter envelope is constructed from one finite radial
moment and the unit-step growth bound. Compactness supplies its bounded
radius and all finite approximation lists. The supplied Borel structure
supplies measurability of every radial observable. Thus the final theorem
has no representation, finite-bracketing, local-approximation or
uniform-convergence hypothesis.
-/

namespace PHI1Paper.FiniteValueLaw

open Set PhiMeans.ChoiceFree PhiMeans.ChoiceFree.BracketedReal
open PhiMeans.ChoiceFree.ExtendedCutIntegral PhiMeans.ChoiceFree.MeasureUniqueness
open PHI1ACFree.CompactAnalysis
set_option autoImplicit false
local notation "C" => CutReal
local notation "Q" => ConstructiveRational
local notation "q" => (ofBase : Q → C)
private local instance (priority := 2000) : IsOrderedRing Q :=
  BracketedReal.orderedRingOfStrictLinearOrder
private local instance (priority := 2000) : NoMaxOrder Q :=
  ⟨fun a => ⟨a + 1, lt_add_of_pos_right a ConstructiveRational.zero_lt_fraction_one⟩⟩
private local instance : IsOrderedRing C := FiniteMeasurablePartition.cutOrderedRing

universe u
variable {X : Type u} {Ω : Type*}
variable [MeasurableSpace X] [MeasurableSpace Ω]

theorem finiteLaw_one_positive : HasPositiveLowerBound (1 : C) :=
  ofBase_hasPositiveLowerBound ConstructiveRational.zero_lt_fraction_one

theorem finiteLaw_nat_nonnegative (n : ℕ) : (0 : C) ≤ q (n : Q) := by
  apply ofBase_le_iff.mpr
  induction n with
  | zero => rw [Nat.cast_zero]
  | succ n ih =>
    rw [Nat.cast_succ]
    exact _root_.add_nonneg ih ConstructiveRational.zero_lt_fraction_one.le

theorem finiteLaw_pow_ge_one {γ : C} (hγ : 1 ≤ γ) (n : ℕ) : 1 ≤ γ^n := by
  induction n with
  | zero => rw [pow_zero]
  | succ n ih =>
    rw [pow_succ]
    exact ih.trans (le_mul_of_one_le_right (finiteLaw_one_positive.nonneg.trans ih) hγ)

theorem finiteLaw_list_cut_upper {I : Type*} (g : I → C) (L : List I) :
    ∃ B : Q, 0 < B ∧ ∀ i ∈ L, g i ≤ q B := by
  induction L with
  | nil => exact ⟨1,ConstructiveRational.zero_lt_fraction_one,fun _ h => (List.not_mem_nil h).elim⟩
  | cons i L ih =>
    obtain ⟨A,hA,hAi⟩ := UniformSimpleApproximation.exists_pos_ofBase_ge (g i)
    obtain ⟨B,hB,hBL⟩ := ih
    refine ⟨max A B,hA.trans_le (le_max_left A B),fun j hj => ?_⟩
    rcases List.mem_cons.mp hj with rfl | hj
    · exact hAi.trans (ofBase_le_iff.mpr (le_max_left A B))
    · exact (hBL j hj).trans (ofBase_le_iff.mpr (le_max_right A B))

/-- Finite-open-subcover compactness gives an integer radius about any
supplied anchor. Only one finite list is used inside the proof. -/
theorem compact_integer_distance_bound
    (d : DistanceData C X) (K : Set X) (hCompact : HasFiniteCutOpenSubcovers.{u,u} d K)
    (anchor : X) : ∃ n : ℕ, ∀ x ∈ K, d.dist anchor x ≤ q (n : Q) := by
  obtain ⟨L,hL⟩ := compact_finite_parameter_net d K hCompact
    ConstructiveRational.zero_lt_fraction_one
  obtain ⟨B,hB,hBL⟩ := finiteLaw_list_cut_upper (fun t : K => d.dist anchor t.val) L
  obtain ⟨n,hn⟩ := Archimedean.arch (B+1) ConstructiveRational.zero_lt_fraction_one
  change B+1 ≤ n • (1 : Q) at hn
  have hCast : B+1 ≤ (n : Q) := by simpa only [nsmul_one] using hn
  refine ⟨n,fun x hx => ?_⟩
  obtain ⟨t,ht,hNear⟩ := hL x hx
  calc
    _ ≤ d.dist anchor t.val+d.dist t.val x := d.triangle anchor t.val x
    _ ≤ q B+q 1 := BracketedReal.add_le_add (hBL t ht)
      ((d.symmetric t.val x).trans_le hNear)
    _ = q (B+1) := (ofBase_add B 1).symm
    _ ≤ q (n : Q) := ofBase_le_iff.mpr hCast

/-- A canonical integrable parameter Lipschitz envelope on the integer
ball about the anchor. Its coefficients depend only on the growth bound. -/
def radialParameterEnvelope (d : DistanceData C X) (φ : C → C)
    (γ : C) (anchor : X) (n : ℕ) (y : X) : C :=
  γ * (φ 1 + γ^n * (φ (d.dist anchor y) + q (n : Q) * φ 1))

theorem radialParameterEnvelope_nonnegative
    (d : DistanceData C X) (φ : C → C) (hn : ∀ t, 0 ≤ t → 0 ≤ φ t)
    {γ : C} (hγ : 1 ≤ γ) (anchor : X) (n : ℕ) :
    ∀ y, 0 ≤ radialParameterEnvelope d φ γ anchor n y := by
  intro y
  exact mul_nonneg (finiteLaw_one_positive.nonneg.trans hγ)
    (BracketedReal.add_nonneg (hn 1 finiteLaw_one_positive.nonneg)
      (mul_nonneg (finiteLaw_one_positive.nonneg.trans (finiteLaw_pow_ge_one hγ n))
        (BracketedReal.add_nonneg (hn _ (d.nonnegative anchor y))
          (mul_nonneg (finiteLaw_nat_nonnegative n) (hn 1 finiteLaw_one_positive.nonneg)))))

theorem radialParameterEnvelope_finite
    (μ : CutMeasure X) (d : DistanceData C X) (φ : C → C)
    (hn : ∀ t, 0 ≤ t → 0 ≤ φ t) {γ : C} (hγ : 1 ≤ γ)
    (anchor : X) (n : ℕ) (hFin : HasFiniteValue μ (fun y => φ (d.dist anchor y))) :
    HasFiniteValue μ (radialParameterEnvelope d φ γ anchor n) := by
  have hγ0 := finiteLaw_one_positive.nonneg.trans hγ
  have hPow0 := finiteLaw_one_positive.nonneg.trans (finiteLaw_pow_ge_one hγ n)
  have ha : HasPositiveLowerBound (γ*γ^n) := finiteLaw_one_positive.mono
    (hγ.trans (le_mul_of_one_le_right hγ0 (finiteLaw_pow_ge_one hγ n)))
  have hb : 0 ≤ γ*(φ 1+γ^n*(q (n : Q)*φ 1)) :=
    mul_nonneg hγ0 (BracketedReal.add_nonneg (hn 1 finiteLaw_one_positive.nonneg)
      (mul_nonneg hPow0 (mul_nonneg (finiteLaw_nat_nonnegative n)
        (hn 1 finiteLaw_one_positive.nonneg))))
  apply hasFiniteValue_of_affine_domination μ (fun y => hn _ (d.nonnegative anchor y)) ha hb hFin
  intro y
  exact le_of_eq (by unfold radialParameterEnvelope; ring)

theorem radialParameterEnvelope_measurable
    (em : ∀ P : Prop, P ∨ ¬ P) (d : DistanceData C X) (φ : C → C)
    (γ : C) (anchor : X) (n : ℕ)
    (hAnchor : HasMeasurableCutLowerRays (fun y => φ (d.dist anchor y))) :
    HasMeasurableCutLowerRays (radialParameterEnvelope d φ γ anchor n) := by
  exact HasMeasurableCutLowerRays.mul em (HasMeasurableCutLowerRays.const em γ)
    (HasMeasurableCutLowerRays.add em (HasMeasurableCutLowerRays.const em (φ 1))
      (HasMeasurableCutLowerRays.mul em (HasMeasurableCutLowerRays.const em (γ^n))
        (HasMeasurableCutLowerRays.add em hAnchor
          (HasMeasurableCutLowerRays.const em (q (n : Q)*φ 1)))))

theorem radialLoss_le_anchor_growth
    (d : DistanceData C X) (φ : C → C) (hn : ∀ t, 0 ≤ t → 0 ≤ φ t)
    (hm : ∀ s t, 0 ≤ s → s ≤ t → φ s ≤ φ t) {γ : C} (hγ : 1 ≤ γ)
    (hStep : ∀ t, 0 ≤ t → φ (t+1) ≤ γ*(φ t+φ 1))
    (anchor t : X) (n : ℕ) (hDist : d.dist anchor t ≤ q (n : Q)) (y : X) :
    φ (d.dist t y) ≤ γ^n*(φ (d.dist anchor y)+q (n : Q)*φ 1) := by
  have hTriangle : d.dist t y ≤ d.dist anchor y+q (n : Q) := by
    calc
      _ ≤ d.dist t anchor+d.dist anchor y := d.triangle t anchor y
      _ = d.dist anchor y+d.dist anchor t := by rw [d.symmetric t anchor]; ring
      _ ≤ _ := BracketedReal.add_le_add le_rfl hDist
  exact (hm _ _ (d.nonnegative t y) hTriangle).trans (by
    simpa only [mul_one] using cutLoss_natStepGrowth finiteLaw_one_positive.nonneg hγ
      (hn 1 finiteLaw_one_positive.nonneg) hStep (d.nonnegative anchor y) n)

/-- The pointwise local parameter Lipschitz estimate is dominated by the
explicit anchor envelope, which is integrable by one-point finiteness. -/
theorem radialLoss_parameter_localLipschitz
    (d : DistanceData C X) (φ : C → C) (hc : HasNonnegativeCutChordConvexity φ)
    (hn : ∀ t, 0 ≤ t → 0 ≤ φ t)
    (hm : ∀ s t, 0 ≤ s → s ≤ t → φ s ≤ φ t) {γ : C} (hγ : 1 ≤ γ)
    (hStep : ∀ t, 0 ≤ t → φ (t+1) ≤ γ*(φ t+φ 1))
    (anchor θ t : X) (n : ℕ) (ht : d.dist anchor t ≤ q (n : Q))
    (hNear : d.dist θ t ≤ 1) (y : X) :
    φ (d.dist θ y) ≤ φ (d.dist t y) +
      d.dist θ t * radialParameterEnvelope d φ γ anchor n y := by
  have hTriangle : d.dist θ y ≤ d.dist t y+d.dist θ t :=
    (d.triangle θ t y).trans_eq (by ring)
  have hBound := radialLoss_le_anchor_growth d φ hn hm hγ hStep anchor t n ht y
  have hγ0 := finiteLaw_one_positive.nonneg.trans hγ
  have hDiff : γ-1 ≤ γ := sub_le_self _ finiteLaw_one_positive.nonneg
  have hCoeff : γ*φ 1+(γ-1)*φ (d.dist t y) ≤
      radialParameterEnvelope d φ γ anchor n y := by
    calc
      _ ≤ γ*φ 1+γ*φ (d.dist t y) := BracketedReal.add_le_add le_rfl
        (mul_le_mul_of_nonneg_right hDiff (hn _ (d.nonnegative t y)))
      _ ≤ γ*φ 1+γ*(γ^n*(φ (d.dist anchor y)+q (n : Q)*φ 1)) :=
        BracketedReal.add_le_add le_rfl (mul_le_mul_of_nonneg_left hBound hγ0)
      _ = _ := by unfold radialParameterEnvelope; ring
  calc
    _ ≤ φ (d.dist t y+d.dist θ t) := hm _ _ (d.nonnegative θ y) hTriangle
    _ ≤ d.dist θ t*(γ*φ 1+(γ-1)*φ (d.dist t y))+φ (d.dist t y) :=
      sub_le_iff_le_add.mp (cutLoss_increment_le_of_unitGrowth hc hStep
        (d.nonnegative t y) (d.nonnegative θ t) hNear)
    _ ≤ d.dist θ t*radialParameterEnvelope d φ γ anchor n y+φ (d.dist t y) :=
      BracketedReal.add_le_add (mul_le_mul_of_nonneg_left hCoeff (d.nonnegative θ t)) le_rfl
    _ = _ := by ring

/-- PHI1 compact Glivenko--Cantelli for one finite-growth convex radial
loss, from the actual finite moment at one centre and the supplied complete
sampling law. The compact parameter set may be uncountable. -/
theorem radial_uniform_cutAverage_on_compact
    (em : ∀ P : Prop, P ∨ ¬ P) {μ : CutMeasure X} (ν : CutMeasure Ω)
    (hComplete : IsCompleteCutMeasure ν) (hprob : μ.total = 1)
    (d : DistanceData C X)
    (hBorel : ∀ U : Set X, @IsOpen X (cutDistanceTopology d) U → MeasurableSet U)
    (K : Set X) (hCompact : HasFiniteCutOpenSubcovers.{u,u} d K)
    (φ : C → C) (hc : HasNonnegativeCutChordConvexity φ)
    (hn : ∀ t, 0 ≤ t → 0 ≤ φ t)
    (hm : ∀ s t, 0 ≤ s → s ≤ t → φ s ≤ φ t)
    {γ : C} (hγ : 1 ≤ γ)
    (hStep : ∀ t, 0 ≤ t → φ (t+1) ≤ γ*(φ t+φ 1))
    (anchor : X) (hFin : HasFiniteValue μ (fun y => φ (d.dist anchor y)))
    (T : ℕ → Ω → X) (hT : ∀ k, Measurable (T k))
    (hMap : ∀ k, ν.map (T k) (hT k) = μ)
    (hind : ∀ i j, i ≠ j → CutEventIndependent ν (hT i) (hT j)) :
    ∃ E : Set Ω, ∃ hE : MeasurableSet E, ν.value E hE = 0 ∧
      ∀ ω ∉ E, CutUniformConvergenceOn K
        (fun n z => cutAverage (fun i => φ (d.dist z (T i ω))) n)
        (finiteRadialObjective em μ d φ hn
          (radial_finiteValue_everywhere_of_growth μ d φ hn hm hγ hStep anchor hFin)) := by
  obtain ⟨n,hBound⟩ := compact_integer_distance_bound d K hCompact anchor
  have hMeas (z : X) : HasMeasurableCutLowerRays (fun y => φ (d.dist z y)) :=
    measurableCutLowerRays_radial_convexLoss d hBorel z hc hn hm
  apply uniform_cutAverage_of_compact_finiteValue_localLipschitz em ν hComplete hprob d K
    hCompact (fun z y => φ (d.dist z y)) (fun z y => hn _ (d.nonnegative z y))
    (radial_finiteValue_everywhere_of_growth μ d φ hn hm hγ hStep anchor hFin) hMeas
    (radialParameterEnvelope d φ γ anchor n)
    (radialParameterEnvelope_nonnegative d φ hn hγ anchor n)
    (radialParameterEnvelope_finite μ d φ hn hγ anchor n hFin)
    (radialParameterEnvelope_measurable em d φ γ anchor n (hMeas anchor))
    1 ConstructiveRational.zero_lt_fraction_one ?_ T hT hMap hind
  intro θ _ t ht hNear y
  exact radialLoss_parameter_localLipschitz d φ hc hn hm hγ hStep
    anchor θ t n (hBound t ht) hNear y

end PHI1Paper.FiniteValueLaw
