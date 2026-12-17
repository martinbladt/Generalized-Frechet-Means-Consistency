module

public import PHI1Paper.Native.ChoiceFreeCutFiniteIntegralSLLN
public import PHI1Paper.Native.ChoiceFreeCutCompleteProbabilityUniform
public import PHI1ACFree.CompactArgminConsistency

@[expose] public section

/-! # Uniform averages from actual finite lower integrals

The scalar strong law is derived from the finite lower-simple integral and
the supplied sampling law. The local approximations and finite bracketing
conditions are explicit mathematical hypotheses; no uniform-convergence
event, event decider, sequence of approximation witnesses, or unbounded
L1 representation is assumed. The last theorem composes this actual sampling
law with compact set-valued approximate-argmin consistency.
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
variable {X Ω ι : Type*} {Θ : Type u}
variable [MeasurableSpace X] [MeasurableSpace Ω]

/-- Actual finite lower integrals are the population targets in the
finite-bracketing uniform law. Individual scalar laws are proved here.
Only existential finite lists occur, separately at each accuracy. -/
theorem uniform_cutAverage_of_finiteValue_brackets_of_complete
    (em : ∀ P : Prop, P ∨ ¬ P) {μ : CutMeasure X} (ν : CutMeasure Ω)
    (hComplete : IsCompleteCutMeasure ν) (hprob : μ.total = 1)
    (active : Set Θ) (f : Θ → X → C) (g : ι → X → C)
    (hf0 : ∀ θ x, 0 ≤ f θ x) (hg0 : ∀ i x, 0 ≤ g i x)
    (hF : ∀ θ, HasFiniteValue μ (f θ)) (hG : ∀ i, HasFiniteValue μ (g i))
    (hgm : ∀ i, HasMeasurableCutLowerRays (g i))
    (T : ℕ → Ω → X) (hT : ∀ k, Measurable (T k))
    (hMap : ∀ k, ν.map (T k) (hT k) = μ)
    (hind : ∀ i j, i ≠ j → CutEventIndependent ν (hT i) (hT j))
    (hbrackets : ∀ η : Q, 0 < η → ∃ L : List (ι × ι), ∀ θ ∈ active,
      ∃ p ∈ L, (∀ x, g p.1 x ≤ f θ x ∧ f θ x ≤ g p.2 x) ∧
        finiteValue em μ (g p.2) (hg0 p.2) (hG p.2) ≤
          finiteValue em μ (g p.1) (hg0 p.1) (hG p.1) + q η) :
    ∃ E : Set Ω, ∃ hE : MeasurableSet E, ν.value E hE = 0 ∧
      ∀ ω ∉ E, CutUniformConvergenceOn active
        (fun n θ => cutAverage (fun i => f θ (T i ω)) n)
        (fun θ => finiteValue em μ (f θ) (hf0 θ) (hF θ)) := by
  apply uniform_cut_limit_of_finite_brackets_of_complete em ν hComplete
    (fun n ω i => cutAverage (fun j => g i (T j ω)) n)
    (fun i => finiteValue em μ (g i) (hg0 i) (hG i))
  · intro i
    exact cutAverage_almostSure_converges_of_pairwiseIndependent_finiteValue
      ν (hg0 i) (hgm i) (hG i) hprob T hT hMap hind em
  · intro η hη
    obtain ⟨L,hL⟩ := hbrackets η hη
    refine ⟨L,fun θ hθ => ?_⟩
    obtain ⟨p,hp,hpt,hWidth⟩ := hL θ hθ
    refine ⟨p,hp,finiteValue_mono em μ (hg0 p.1) (hf0 θ) (hG p.1) (hF θ)
      (fun x => (hpt x).1),finiteValue_mono em μ (hf0 θ) (hg0 p.2) (hF θ)
      (hG p.2) (fun x => (hpt x).2),hWidth,?_⟩
    exact fun n ω => ⟨cutAverage_mono (fun j => (hpt (T j ω)).1) n,
      cutAverage_mono (fun j => (hpt (T j ω)).2) n⟩

/-- A useful integral estimate at the actual finite-value interface.
The additive error is a finite lower-integrable nonnegative observable. -/
theorem finiteValue_upper_of_constant_and_tail
    (em : ∀ P : Prop, P ∨ ¬ P) {μ : CutMeasure X} (hprob : μ.total = 1)
    {f g W : X → C} (hf : ∀ x, 0 ≤ f x) (hg : ∀ x, 0 ≤ g x)
    (hW : ∀ x, 0 ≤ W x) (hgm : HasMeasurableCutLowerRays g)
    (hWm : HasMeasurableCutLowerRays W)
    (hF : HasFiniteValue μ f) (hG : HasFiniteValue μ g) (hFinW : HasFiniteValue μ W)
    {e : C} (he : 0 ≤ e) (hDom : ∀ x, f x ≤ g x + e + W x) :
    finiteValue em μ f hf hF ≤
      finiteValue em μ g hg hG + e + finiteValue em μ W hW hFinW := by
  have hgW (x : X) : 0 ≤ g x + W x := BracketedReal.add_nonneg (hg x) (hW x)
  have hSum := hasFiniteValue_add em μ hg hW
    (HasMeasurableCutLowerRays.thresholds em hgm)
    (HasMeasurableCutLowerRays.thresholds em hWm) hG hFinW
  have hone : HasPositiveLowerBound (1 : C) :=
    ofBase_hasPositiveLowerBound ConstructiveRational.zero_lt_fraction_one
  have H := finiteValue_le_affine em μ hgW hf hSum hF hone he (fun x => show
      f x ≤ 1 * (g x + W x) + e from (hDom x).trans_eq (by simp only [one_mul]; abel))
  rw [finiteValue_add em μ hg hW
    (HasMeasurableCutLowerRays.thresholds em hgm)
    (HasMeasurableCutLowerRays.thresholds em hWm) hG hFinW hSum,
    one_mul,hprob,mul_one] at H
  exact H.trans_eq (by abel)

theorem finiteLaw_small_thrice {ε : Q} (hε : 0 < ε) :
    ∃ η : Q, 0 < η ∧ η+η+η ≤ ε := by
  obtain ⟨s,hs,hss⟩ := UniformSimpleApproximation.exists_rational_half hε
  obtain ⟨η,hη,hηη⟩ := UniformSimpleApproximation.exists_rational_half hs
  refine ⟨η,hη,?_⟩
  have hηs : η ≤ s := by
    rw [← hηη]
    exact le_add_of_nonneg_right hη.le
  calc
    η+η+η = s+η := by rw [hηη]
    _ ≤ s+s := _root_.add_le_add le_rfl hηs
    _ = ε := hss

theorem finiteLaw_average_add (f g : ℕ → C) (n : ℕ) :
    cutAverage (fun i => f i+g i) n = cutAverage f n+cutAverage g n := by
  have H (j : ℕ) : partialSum (fun i => f i+g i) j = partialSum f j+partialSum g j := by
    induction j with
    | zero => simp only [partialSum,BracketedReal.zero_add]
    | succ j ih => rw [partialSum,partialSum,partialSum,ih]; abel
  simp only [cutAverage,H,add_mul]

theorem finiteLaw_average_upper {f g W : X → C} (e : C)
    (h : ∀ y, f y ≤ g y+e+W y) (sample : ℕ → X) {n : ℕ} (hn : 0 < n) :
    cutAverage (fun i => f (sample i)) n ≤
      cutAverage (fun i => g (sample i)) n+e+cutAverage (fun i => W (sample i)) n := by
  calc
    _ ≤ cutAverage (fun i => (g (sample i)+e)+W (sample i)) n :=
      cutAverage_mono (fun i => h (sample i)) n
    _ = _ := by
      rw [finiteLaw_average_add,finiteLaw_average_add,cutAverage_const_of_pos e hn]

/-- Actual finite-integral local approximations yield a uniform law from
measurable pairwise-independent identically distributed samples.

The finite list and the small integral error observable are existential
separately at each accuracy. They are never assembled by countable choice.
Completeness is used only to make canonical null-covered failure events
measurable. No empirical uniform-deviation measurability is assumed. -/
theorem uniform_cutAverage_of_finiteValue_localApproximations_of_complete
    (em : ∀ P : Prop, P ∨ ¬ P) {μ : CutMeasure X} (ν : CutMeasure Ω)
    (hComplete : IsCompleteCutMeasure ν) (hprob : μ.total = 1)
    (active : Set Θ) (f : Θ → X → C)
    (hf0 : ∀ θ x, 0 ≤ f θ x) (hF : ∀ θ, HasFiniteValue μ (f θ))
    (hfm : ∀ θ, HasMeasurableCutLowerRays (f θ))
    (T : ℕ → Ω → X) (hT : ∀ k, Measurable (T k))
    (hMap : ∀ k, ν.map (T k) (hT k) = μ)
    (hind : ∀ i j, i ≠ j → CutEventIndependent ν (hT i) (hT j))
    (hLocal : ∀ η : Q, 0 < η → ∃ L : List active, ∃ W : X → C,
      ∃ hW : ∀ y, 0 ≤ W y, ∃ hFinW : HasFiniteValue μ W,
        HasMeasurableCutLowerRays W ∧ finiteValue em μ W hW hFinW ≤ q η ∧
      ∀ θ ∈ active, ∃ t ∈ L, ∀ y, f θ y ≤ f t.val y+q η+W y ∧
        f t.val y ≤ f θ y+q η+W y) :
    ∃ E : Set Ω, ∃ hE : MeasurableSet E, ν.value E hE = 0 ∧
      ∀ ω ∉ E, CutUniformConvergenceOn active
        (fun n θ => cutAverage (fun i => f θ (T i ω)) n)
        (fun θ => finiteValue em μ (f θ) (hf0 θ) (hF θ)) := by
  refine uniform_cut_limit_of_finiteApproximation_of_complete em ν hComplete (F :=
    fun n ω θ => cutAverage (fun i => f θ (T i ω)) n) ?_ ?_
  · intro θ _
    exact cutAverage_almostSure_converges_of_pairwiseIndependent_finiteValue
      ν (hf0 θ) (hfm θ) (hF θ) hprob T hT hMap hind em
  · intro ε hε
    obtain ⟨η,hη,hBudget⟩ := finiteLaw_small_thrice hε
    obtain ⟨L,W,hW0,hFinW,hWmeas,hSmall,hL⟩ := hLocal η hη
    obtain ⟨E,hE,h0E,hW⟩ :=
      cutAverage_almostSure_converges_of_pairwiseIndependent_finiteValue
        ν hW0 hWmeas hFinW hprob T hT hMap hind em
    refine ⟨L,E,hE,h0E,fun ω hω => ?_⟩
    obtain ⟨N,hN⟩ := cutConvergesTo_iff_dist.mp (hW ω hω) η hη
    refine ⟨max 1 N,fun n hn θ hθ => ?_⟩
    have hnPos : 0 < n := (Nat.zero_lt_succ 0).trans_le ((le_max_left 1 N).trans hn)
    have hη₀ : (0 : C) ≤ q η := ofBase_le_iff.mpr hη.le
    have hTail : cutAverage (fun i => W (T i ω)) n ≤ q η+q η :=
      ((cutDistanceData_dist_le_iff hη₀).mp (hN n ((le_max_right 1 N).trans hn))).1.trans
        (BracketedReal.add_le_add hSmall le_rfl)
    obtain ⟨t,ht,hpt⟩ := hL θ hθ
    have hThree : q η+(q η+q η) ≤ q ε := by
      rw [← BracketedReal.add_assoc,← ofBase_add,← ofBase_add]
      exact ofBase_le_iff.mpr hBudget
    have hTwo : q η+q η ≤ q ε := (le_add_of_nonneg_left hη₀).trans hThree
    refine ⟨t,ht,?_,?_⟩
    · apply (cutDistanceData_dist_le_iff (ofBase_le_iff.mpr hε.le)).mpr
      constructor
      · calc
          _ ≤ cutAverage (fun i => f t.val (T i ω)) n+q η+
              cutAverage (fun i => W (T i ω)) n :=
            finiteLaw_average_upper (q η) (fun y => (hpt y).1) _ hnPos
          _ ≤ _ := by
            rw [BracketedReal.add_assoc]
            exact BracketedReal.add_le_add le_rfl
              ((BracketedReal.add_le_add le_rfl hTail).trans hThree)
      · calc
          _ ≤ cutAverage (fun i => f θ (T i ω)) n+q η+
              cutAverage (fun i => W (T i ω)) n :=
            finiteLaw_average_upper (q η) (fun y => (hpt y).2) _ hnPos
          _ ≤ _ := by
            rw [BracketedReal.add_assoc]
            exact BracketedReal.add_le_add le_rfl
              ((BracketedReal.add_le_add le_rfl hTail).trans hThree)
    · apply (cutDistanceData_dist_le_iff (ofBase_le_iff.mpr hε.le)).mpr
      constructor
      · calc
          _ ≤ finiteValue em μ (f θ) (hf0 θ) (hF θ)+q η+
              finiteValue em μ W hW0 hFinW :=
            finiteValue_upper_of_constant_and_tail em hprob (hf0 t.val) (hf0 θ)
              hW0 (hfm θ) hWmeas (hF t.val) (hF θ) hFinW hη₀ (fun y => (hpt y).2)
          _ ≤ _ := by
            rw [BracketedReal.add_assoc]
            exact BracketedReal.add_le_add le_rfl
              ((BracketedReal.add_le_add le_rfl hSmall).trans hTwo)
      · calc
          _ ≤ finiteValue em μ (f t.val) (hf0 t.val) (hF t.val)+q η+
              finiteValue em μ W hW0 hFinW :=
            finiteValue_upper_of_constant_and_tail em hprob (hf0 θ) (hf0 t.val)
              hW0 (hfm t.val) hWmeas (hF θ) (hF t.val) hFinW hη₀ (fun y => (hpt y).1)
          _ ≤ _ := by
            rw [BracketedReal.add_assoc]
            exact BracketedReal.add_le_add le_rfl
              ((BracketedReal.add_le_add le_rfl hSmall).trans hTwo)

/-- Full sampling-to-argmin bridge on a supplied compact candidate set.
Every approximate minimizer approaches the whole actual population argmin
set. No family of selected empirical or population minimizers is used. -/
theorem approximateMin_almostSure_of_finiteValue_localApproximations
    (em : ∀ P : Prop, P ∨ ¬ P) {μ : CutMeasure X} (ν : CutMeasure Ω)
    (hComplete : IsCompleteCutMeasure ν) (hprob : μ.total = 1)
    (d : DistanceData C Θ) (K : Set Θ) (hCompact : HasFiniteCutOpenSubcovers.{u,u} d K)
    (hNonempty : K.Nonempty) (f : Θ → X → C)
    (hf0 : ∀ θ x, 0 ≤ f θ x) (hF : ∀ θ, HasFiniteValue μ (f θ))
    (hfm : ∀ θ, HasMeasurableCutLowerRays (f θ))
    (hMod : CutUniformScalarModulus d K (fun θ => finiteValue em μ (f θ) (hf0 θ) (hF θ)))
    (T : ℕ → Ω → X) (hT : ∀ k, Measurable (T k))
    (hMap : ∀ k, ν.map (T k) (hT k) = μ)
    (hind : ∀ i j, i ≠ j → CutEventIndependent ν (hT i) (hT j))
    (hLocal : ∀ η : Q, 0 < η → ∃ L : List K, ∃ W : X → C,
      ∃ hW : ∀ y, 0 ≤ W y, ∃ hFinW : HasFiniteValue μ W,
        HasMeasurableCutLowerRays W ∧ finiteValue em μ W hW hFinW ≤ q η ∧
      ∀ θ ∈ K, ∃ t ∈ L, ∀ y, f θ y ≤ f t.val y+q η+W y ∧
        f t.val y ≤ f θ y+q η+W y)
    {err : ℕ → C}
    (he : ∀ η : Q, 0 < η → ∃ N : ℕ, ∀ n ≥ N, err n ≤ q η) :
    ∃ E : Set Ω, ∃ hE : MeasurableSet E, ν.value E hE = 0 ∧ ∀ ω ∉ E,
      ∀ ε : Q, 0 < ε → ∃ N : ℕ, ∀ n ≥ N, ∀ θ : Θ,
        IsCutApproximateMinOn (fun t => cutAverage (fun i => f t (T i ω)) n) K θ (err n) →
          ∃ z ∈ cutArgminSet (fun t => finiteValue em μ (f t) (hf0 t) (hF t)) K,
            d.dist θ z ≤ q ε := by
  apply cutApproximateMinOn_almostSure_near_argmin_of_compact_of_em
    ν d hCompact hNonempty hMod em ?_ he
  exact uniform_cutAverage_of_finiteValue_localApproximations_of_complete
    em ν hComplete hprob K f hf0 hF hfm T hT hMap hind hLocal

end PHI1Paper.FiniteValueLaw
