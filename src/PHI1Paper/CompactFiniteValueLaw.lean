module

public import PHI1Paper.FiniteValueUniformLaw

@[expose] public section

/-! # Compact parameter laws with an actual integrable Lipschitz bound

Finite approximation lists are derived from finite-open-subcover compactness.
Their error observables are explicitly scaled copies of one nonnegative
finite-integral Lipschitz bound. Consequently no approximation hypothesis,
selector, or supplied uniform-convergence event remains in the final law.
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
variable {X Ω : Type*} {Θ : Type u}
variable [MeasurableSpace X] [MeasurableSpace Ω]

/-- Compactness supplies one finite list of actual parameter points at
each positive rational radius. No sequence of nets is selected. -/
theorem compact_finite_parameter_net
    (d : DistanceData C Θ) (K : Set Θ) (hCompact : HasFiniteCutOpenSubcovers.{u,u} d K)
    {δ : Q} (hδ : 0 < δ) :
    ∃ L : List K, ∀ θ ∈ K, ∃ t ∈ L, d.dist θ t.val ≤ q δ := by
  obtain ⟨L,hL⟩ := hCompact K (fun t => cutRationalOpenBall d t.val δ)
    (fun t => isCutOpenIn_cutRationalOpenBall d K t.val δ) (fun θ hθ => by
      refine ⟨⟨θ,hθ⟩,0,hδ,?_⟩
      change d.dist θ θ ≤ q 0
      rw [(d.eq_zero_iff θ θ).mpr rfl]
      exact le_rfl)
  refine ⟨L,fun θ hθ => ?_⟩
  obtain ⟨t,ht,s,hs,hDist⟩ := hL θ hθ
  exact ⟨t,ht,(d.symmetric θ t.val).trans_le (hDist.trans (ofBase_le_iff.mpr hs.le))⟩

/-- An actual finite lower integral has arbitrarily small explicitly
scaled copies. The scalar is rational and obtained in one existential proof. -/
theorem finiteValue_small_rational_scale
    (em : ∀ P : Prop, P ∨ ¬ P) {μ : CutMeasure X}
    (G : X → C) (hG0 : ∀ x, 0 ≤ G x) (hG : HasFiniteValue μ G)
    {η : Q} (hη : 0 < η) :
    ∃ δ : Q, 0 < δ ∧
      ∃ hW : ∀ x, 0 ≤ q δ * G x,
      ∃ hFinW : HasFiniteValue μ (fun x => q δ * G x),
        finiteValue em μ (fun x => q δ * G x) hW hFinW ≤ q η := by
  obtain ⟨B,hB,hIB⟩ := UniformSimpleApproximation.exists_pos_ofBase_ge
    (finiteValue em μ G hG0 hG)
  let δ : Q := fieldRatio η B
  have hδ : 0 < δ := fieldRatio_pos hη hB
  have hδC : HasPositiveLowerBound (q δ) := ofBase_hasPositiveLowerBound hδ
  have hW (x : X) : 0 ≤ q δ * G x := mul_nonneg hδC.nonneg (hG0 x)
  have hFinW : HasFiniteValue μ (fun x => q δ * G x) :=
    hasFiniteValue_of_affine_domination μ hG0 hδC le_rfl hG
      (fun x => by rw [_root_.add_zero])
  refine ⟨δ,hδ,hW,hFinW,?_⟩
  have H := finiteValue_le_affine em μ hG0 hW hG hFinW hδC le_rfl
    (fun x => show q δ * G x ≤ q δ * G x + 0 from by rw [_root_.add_zero])
  rw [zero_mul,_root_.add_zero] at H
  calc
    _ ≤ q δ * finiteValue em μ G hG0 hG := H
    _ ≤ q δ * q B := mul_le_mul_of_nonneg_left hIB hδC.nonneg
    _ = q η := by rw [← ofBase_mul]; exact congrArg q (fieldRatio_mul_cancel η B hB.ne')

/-- Finite local integral approximations follow from compactness and a
single finite-integral bound for the parameter Lipschitz constants. -/
theorem finiteValue_localApproximations_of_compact_lipschitz
    (em : ∀ P : Prop, P ∨ ¬ P) {μ : CutMeasure X}
    (d : DistanceData C Θ) (K : Set Θ) (hCompact : HasFiniteCutOpenSubcovers.{u,u} d K)
    (f : Θ → X → C) (G : X → C) (hG0 : ∀ x, 0 ≤ G x)
    (hG : HasFiniteValue μ G) (hGm : HasMeasurableCutLowerRays G)
    (hLip : ∀ θ ∈ K, ∀ t ∈ K, ∀ x, f θ x ≤ f t x + d.dist θ t * G x) :
    ∀ η : Q, 0 < η → ∃ L : List K, ∃ W : X → C,
      ∃ hW : ∀ y, 0 ≤ W y, ∃ hFinW : HasFiniteValue μ W,
        HasMeasurableCutLowerRays W ∧ finiteValue em μ W hW hFinW ≤ q η ∧
      ∀ θ ∈ K, ∃ t ∈ L, ∀ y, f θ y ≤ f t.val y+q η+W y ∧
        f t.val y ≤ f θ y+q η+W y := by
  intro η hη
  obtain ⟨δ,hδ,hW,hFinW,hSmall⟩ := finiteValue_small_rational_scale em G hG0 hG hη
  obtain ⟨L,hL⟩ := compact_finite_parameter_net d K hCompact hδ
  refine ⟨L,(fun x => q δ * G x),hW,hFinW,
    HasMeasurableCutLowerRays.mul em (HasMeasurableCutLowerRays.const em (q δ)) hGm,
    hSmall,fun θ hθ => ?_⟩
  obtain ⟨t,ht,hDist⟩ := hL θ hθ
  refine ⟨t,ht,fun x => ⟨?_,?_⟩⟩
  · calc
      _ ≤ f t.val x + d.dist θ t.val * G x := hLip θ hθ t.val t.property x
      _ ≤ f t.val x + q δ * G x :=
        BracketedReal.add_le_add le_rfl (mul_le_mul_of_nonneg_right hDist (hG0 x))
      _ ≤ _ := BracketedReal.add_le_add
        (le_add_of_nonneg_right (ofBase_le_iff.mpr hη.le)) le_rfl

  · calc
      _ ≤ f θ x + d.dist t.val θ * G x := hLip t.val t.property θ hθ x
      _ ≤ f θ x + q δ * G x := BracketedReal.add_le_add le_rfl
        (mul_le_mul_of_nonneg_right ((d.symmetric t.val θ).trans_le hDist) (hG0 x))
      _ ≤ _ := BracketedReal.add_le_add
        (le_add_of_nonneg_right (ofBase_le_iff.mpr hη.le)) le_rfl

/-- A fixed positive radius suffices for the pointwise Lipschitz bound.
The covering radius is decreased inside each finite approximation proof. -/
theorem finiteValue_localApproximations_of_compact_localLipschitz
    (em : ∀ P : Prop, P ∨ ¬ P) {μ : CutMeasure X}
    (d : DistanceData C Θ) (K : Set Θ) (hCompact : HasFiniteCutOpenSubcovers.{u,u} d K)
    (f : Θ → X → C) (G : X → C) (hG0 : ∀ x, 0 ≤ G x)
    (hG : HasFiniteValue μ G) (hGm : HasMeasurableCutLowerRays G)
    (r : Q) (hr : 0 < r)
    (hLip : ∀ θ ∈ K, ∀ t ∈ K, d.dist θ t ≤ q r →
      ∀ x, f θ x ≤ f t x + d.dist θ t * G x) :
    ∀ η : Q, 0 < η → ∃ L : List K, ∃ W : X → C,
      ∃ hW : ∀ y, 0 ≤ W y, ∃ hFinW : HasFiniteValue μ W,
        HasMeasurableCutLowerRays W ∧ finiteValue em μ W hW hFinW ≤ q η ∧
      ∀ θ ∈ K, ∃ t ∈ L, ∀ y, f θ y ≤ f t.val y+q η+W y ∧
        f t.val y ≤ f θ y+q η+W y := by
  intro η hη
  obtain ⟨δ,hδ,hW,hFinW,hSmall⟩ := finiteValue_small_rational_scale em G hG0 hG hη
  obtain ⟨L,hL⟩ := compact_finite_parameter_net d K hCompact (lt_min hδ hr)
  refine ⟨L,(fun x => q δ * G x),hW,hFinW,
    HasMeasurableCutLowerRays.mul em (HasMeasurableCutLowerRays.const em (q δ)) hGm,
    hSmall,fun θ hθ => ?_⟩
  obtain ⟨t,ht,hNear⟩ := hL θ hθ
  have hDist : d.dist θ t.val ≤ q δ := hNear.trans (ofBase_le_iff.mpr (min_le_left δ r))
  have hRadius : d.dist θ t.val ≤ q r := hNear.trans (ofBase_le_iff.mpr (min_le_right δ r))
  refine ⟨t,ht,fun x => ⟨?_,?_⟩⟩
  · calc
      _ ≤ f t.val x + d.dist θ t.val * G x := hLip θ hθ t.val t.property hRadius x
      _ ≤ f t.val x + q δ * G x :=
        BracketedReal.add_le_add le_rfl (mul_le_mul_of_nonneg_right hDist (hG0 x))
      _ ≤ _ := BracketedReal.add_le_add
        (le_add_of_nonneg_right (ofBase_le_iff.mpr hη.le)) le_rfl
  · calc
      _ ≤ f θ x + d.dist t.val θ * G x :=
        hLip t.val t.property θ hθ ((d.symmetric t.val θ).trans_le hRadius) x
      _ ≤ f θ x + q δ * G x := BracketedReal.add_le_add le_rfl
        (mul_le_mul_of_nonneg_right ((d.symmetric t.val θ).trans_le hDist) (hG0 x))
      _ ≤ _ := BracketedReal.add_le_add
        (le_add_of_nonneg_right (ofBase_le_iff.mpr hη.le)) le_rfl

/-- A compact uniform strong law with all finite approximations derived.
The probabilistic inputs are the actual finite lower integrals and a
supplied complete common-marginal pairwise-independent sampling law. -/
theorem uniform_cutAverage_of_compact_finiteValue_lipschitz
    (em : ∀ P : Prop, P ∨ ¬ P) {μ : CutMeasure X} (ν : CutMeasure Ω)
    (hComplete : IsCompleteCutMeasure ν) (hprob : μ.total = 1)
    (d : DistanceData C Θ) (K : Set Θ) (hCompact : HasFiniteCutOpenSubcovers.{u,u} d K)
    (f : Θ → X → C) (hf0 : ∀ θ x, 0 ≤ f θ x)
    (hF : ∀ θ, HasFiniteValue μ (f θ)) (hfm : ∀ θ, HasMeasurableCutLowerRays (f θ))
    (G : X → C) (hG0 : ∀ x, 0 ≤ G x) (hG : HasFiniteValue μ G)
    (hGm : HasMeasurableCutLowerRays G)
    (hLip : ∀ θ ∈ K, ∀ t ∈ K, ∀ x, f θ x ≤ f t x + d.dist θ t * G x)
    (T : ℕ → Ω → X) (hT : ∀ k, Measurable (T k))
    (hMap : ∀ k, ν.map (T k) (hT k) = μ)
    (hind : ∀ i j, i ≠ j → CutEventIndependent ν (hT i) (hT j)) :
    ∃ E : Set Ω, ∃ hE : MeasurableSet E, ν.value E hE = 0 ∧
      ∀ ω ∉ E, CutUniformConvergenceOn K
        (fun n θ => cutAverage (fun i => f θ (T i ω)) n)
        (fun θ => finiteValue em μ (f θ) (hf0 θ) (hF θ)) := by
  apply uniform_cutAverage_of_finiteValue_localApproximations_of_complete
    em ν hComplete hprob K f hf0 hF hfm T hT hMap hind
  exact finiteValue_localApproximations_of_compact_lipschitz em d K hCompact f G hG0 hG hGm hLip

/-- The compact uniform law also follows from a local parameter Lipschitz
bound, with one common positive radius and one integrable envelope. -/
theorem uniform_cutAverage_of_compact_finiteValue_localLipschitz
    (em : ∀ P : Prop, P ∨ ¬ P) {μ : CutMeasure X} (ν : CutMeasure Ω)
    (hComplete : IsCompleteCutMeasure ν) (hprob : μ.total = 1)
    (d : DistanceData C Θ) (K : Set Θ) (hCompact : HasFiniteCutOpenSubcovers.{u,u} d K)
    (f : Θ → X → C) (hf0 : ∀ θ x, 0 ≤ f θ x)
    (hF : ∀ θ, HasFiniteValue μ (f θ)) (hfm : ∀ θ, HasMeasurableCutLowerRays (f θ))
    (G : X → C) (hG0 : ∀ x, 0 ≤ G x) (hG : HasFiniteValue μ G)
    (hGm : HasMeasurableCutLowerRays G) (r : Q) (hr : 0 < r)
    (hLip : ∀ θ ∈ K, ∀ t ∈ K, d.dist θ t ≤ q r →
      ∀ x, f θ x ≤ f t x + d.dist θ t * G x)
    (T : ℕ → Ω → X) (hT : ∀ k, Measurable (T k))
    (hMap : ∀ k, ν.map (T k) (hT k) = μ)
    (hind : ∀ i j, i ≠ j → CutEventIndependent ν (hT i) (hT j)) :
    ∃ E : Set Ω, ∃ hE : MeasurableSet E, ν.value E hE = 0 ∧
      ∀ ω ∉ E, CutUniformConvergenceOn K
        (fun n θ => cutAverage (fun i => f θ (T i ω)) n)
        (fun θ => finiteValue em μ (f θ) (hf0 θ) (hF θ)) := by
  apply uniform_cutAverage_of_finiteValue_localApproximations_of_complete
    em ν hComplete hprob K f hf0 hF hfm T hT hMap hind
  exact finiteValue_localApproximations_of_compact_localLipschitz
    em d K hCompact f G hG0 hG hGm r hr hLip

end PHI1Paper.FiniteValueLaw
