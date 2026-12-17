module

public import PHI1Paper.Native.ChoiceFreeCutFiniteIntegralSLLN
public import PHI1Paper.Native.ChoiceFreeCutCompleteProbabilityUniform
public import PHI1Paper.Native.ChoiceFreeCutRationalAveragePresentation
@[expose] public section

/-! # Uniform laws from a finite lower integral and local finite nets
Source candidate; kernel and transitive axiom replay required.
At one tolerance, use a single hard truncation of the envelope. Neither a
selected sequence of finite nets nor an unbounded L1 representation is used.
-/
namespace PhiMeans.ChoiceFree.PHI1

open Set BracketedReal ExtendedCutIntegral
set_option autoImplicit false
local notation "C" => CutReal
local notation "Q" => ConstructiveRational
local notation "q" => (ofBase : Q → C)
private local instance (priority := 2000) : IsOrderedRing Q :=
  BracketedReal.orderedRingOfStrictLinearOrder
private local instance (priority := 2000) : NoMaxOrder Q :=
  ⟨fun a => ⟨a + 1, lt_add_of_pos_right a ConstructiveRational.zero_lt_fraction_one⟩⟩
private local instance : IsOrderedRing C := FiniteMeasurablePartition.cutOrderedRing

private theorem one_pos : HasPositiveLowerBound (1 : C) :=
  ofBase_hasPositiveLowerBound ConstructiveRational.zero_lt_fraction_one

private theorem average_add (f g : ℕ → C) (n : ℕ) :
    cutAverage (fun i => f i + g i) n = cutAverage f n + cutAverage g n := by
  have hs : ∀ k : ℕ, partialSum (fun i => f i+g i) k = partialSum f k+partialSum g k := by
    intro k
    induction k with
    | zero => exact (_root_.add_zero (0 : C)).symm
    | succ k ih =>
      change partialSum (fun i => f i+g i) k+(f k+g k) =
        (partialSum f k+f k)+(partialSum g k+g k)
      rw [ih]
      abel
  unfold cutAverage
  rw [hs, add_mul]

variable {X Ω Θ : Type*} [MeasurableSpace X] [MeasurableSpace Ω]

/-- The actual finite integral inherits a pointwise oscillation bound by
one nonnegative, finite-integral error function plus a constant. -/
theorem finiteValue_dist_le_of_const_add_error
    (em : ∀ P : Prop, P ∨ ¬ P) (μ : CutMeasure X) (hProb : μ.total = 1)
    {f g e : X → C} (hf : ∀ x, 0 ≤ f x) (hg : ∀ x, 0 ≤ g x) (he : ∀ x, 0 ≤ e x)
    (hmf : HasMeasurableCutLowerRays f) (hmg : HasMeasurableCutLowerRays g)
    (hme : HasMeasurableCutLowerRays e) (hF : HasFiniteValue μ f)
    (hG : HasFiniteValue μ g) (hE : HasFiniteValue μ e)
    {b : C} (hb : 0 ≤ b) (hClose : ∀ x, cutDistanceData.dist (f x) (g x) ≤ e x+b) :
    cutDistanceData.dist (finiteValue em μ f hf hF) (finiteValue em μ g hg hG) ≤
      finiteValue em μ e he hE + b := by
  have hEn := finiteValue_nonnegative em μ he hE
  apply (cutDistanceData_dist_le_iff (_root_.add_nonneg hEn hb)).mpr
  have aux {u v : X → C} (hu : ∀ x, 0 ≤ u x) (hv : ∀ x, 0 ≤ v x)
      (hmv : HasMeasurableCutLowerRays v) (hU : HasFiniteValue μ u)
      (hV : HasFiniteValue μ v) (hUV : ∀ x, u x ≤ v x+(e x+b)) :
      finiteValue em μ u hu hU ≤ finiteValue em μ v hv hV+(finiteValue em μ e he hE+b) := by
    let hSum := hasFiniteValue_add em μ hv he (hmv.thresholds em) (hme.thresholds em) hV hE
    have H := finiteValue_le_affine em μ (fun x => _root_.add_nonneg (hv x) (he x)) hu
      hSum hU one_pos hb (fun x => by
        simpa only [one_mul, _root_.add_assoc] using hUV x)
    rw [one_mul, hProb, mul_one,
      finiteValue_add em μ hv he (hmv.thresholds em) (hme.thresholds em) hV hE hSum,
      _root_.add_assoc] at H
    exact H
  exact ⟨aux hf hg hmg hF hG (fun x =>
    ((cutDistanceData_dist_le_iff (_root_.add_nonneg (he x) hb)).mp (hClose x)).1),
    aux hg hf hmf hG hF (fun x =>
    ((cutDistanceData_dist_le_iff (_root_.add_nonneg (he x) hb)).mp (hClose x)).2)⟩

/-- The same oscillation estimate for averages, with no measurable
selection and no use of a population representation. -/
theorem average_dist_le_of_const_add_error {f g e : ℕ → C} (he : ∀ i, 0 ≤ e i)
    {b : C} (hb : 0 ≤ b) (hClose : ∀ i, cutDistanceData.dist (f i) (g i) ≤ e i+b)
    {n : ℕ} (hn : 0 < n) :
    cutDistanceData.dist (cutAverage f n) (cutAverage g n) ≤ cutAverage e n+b := by
  have hEn : 0 ≤ cutAverage e n := by
    have H := cutAverage_mono he n
    rw [cutAverage_const_of_pos 0 hn] at H
    exact H
  apply (cutDistanceData_dist_le_iff (_root_.add_nonneg hEn hb)).mpr
  have aux {u v : ℕ → C} (h : ∀ i, u i ≤ v i+(e i+b)) :
      cutAverage u n ≤ cutAverage v n+(cutAverage e n+b) := by
    have H := cutAverage_mono h n
    rw [average_add, average_add, cutAverage_const_of_pos b hn] at H
    exact H
  exact ⟨aux (fun i => ((cutDistanceData_dist_le_iff (_root_.add_nonneg (he i) hb)).mp
    (hClose i)).1), aux (fun i => ((cutDistanceData_dist_le_iff (_root_.add_nonneg (he i) hb)).mp
    (hClose i)).2)⟩

/-- Two nonnegative functions dominated by the same envelope differ by at
most that envelope. Inside its hard-truncation core the local net estimate
replaces this crude bound. -/
theorem local_net_global_error (em : ∀ P : Prop, P ∨ ¬ P)
    {H f g : X → C} (hH : ∀ x, 0 ≤ H x) (hf : ∀ x, 0 ≤ f x)
    (hg : ∀ x, 0 ≤ g x) (hfH : ∀ x, f x ≤ H x) (hgH : ∀ x, g x ≤ H x)
    (hE : ∀ n, MeasurableSet (integerTruncationEvent H n)) (N : ℕ)
    {b : C} (hb : 0 ≤ b)
    (hLocal : ∀ x, x ∉ integerTruncationEvent H N → cutDistanceData.dist (f x) (g x) ≤ b) :
    ∀ x, cutDistanceData.dist (f x) (g x) ≤ H x-relationalIntegerTruncation H N hE em x+b := by
  intro x
  rcases em (x ∈ integerTruncationEvent H N) with hx | hx
  · rw [relationalIntegerTruncation_of_mem H N hE em hx,sub_zero]
    have hD : cutDistanceData.dist (f x) (g x) ≤ H x := by
      apply (cutDistanceData_dist_le_iff (hH x)).mpr
      exact ⟨(hfH x).trans (le_add_of_nonneg_left (hg x)),
        (hgH x).trans (le_add_of_nonneg_left (hf x))⟩
    exact hD.trans (le_add_of_nonneg_right hb)
  · rw [relationalIntegerTruncation_of_not_mem H N hE em hx,sub_self,_root_.zero_add]
    exact hLocal x hx

/-- Generic Glivenko--Cantelli bridge. A local finite actual net on every
integer envelope core plus finiteness of the envelope suffice. Finiteness
of the individual integrals is derived by domination. Completeness is
used only to combine canonical deviation events. -/
theorem uniform_finiteValue_of_localNets
    (em : ∀ P : Prop, P ∨ ¬ P) (μ : CutMeasure X) (ν : CutMeasure Ω)
    (hProb : μ.total = 1) (hComplete : MeasureUniqueness.IsCompleteCutMeasure ν)
    (H : X → C) (hH : ∀ x, 0 ≤ H x) (hmH : HasMeasurableCutLowerRays H)
    (hFinH : HasFiniteValue μ H) (f : Θ → X → C)
    (hf : ∀ θ x, 0 ≤ f θ x) (hmf : ∀ θ, HasMeasurableCutLowerRays (f θ))
    (hDom : ∀ θ x, f θ x ≤ H x)
    (hNets : ∀ N : ℕ, ∀ b : Q, 0 < b → ∃ L : List Θ, ∀ θ : Θ, ∃ t ∈ L,
      ∀ x, x ∉ integerTruncationEvent H N → cutDistanceData.dist (f θ x) (f t x) ≤ q b)
    (T : ℕ → Ω → X) (hT : ∀ k, Measurable (T k))
    (hMap : ∀ k, ν.map (T k) (hT k) = μ)
    (hind : ∀ i j, i ≠ j → CutEventIndependent ν (hT i) (hT j)) :
    let hFin (θ : Θ) := hasFiniteValue_mono μ hFinH (hDom θ)
    let F (θ : Θ) := finiteValue em μ (f θ) (hf θ) (hFin θ)
    let G (n : ℕ) (ω : Ω) (θ : Θ) := cutAverage (fun i => f θ (T i ω)) n
    ∃ E : Set Ω, ∃ hE : MeasurableSet E, ν.value E hE = 0 ∧
      ∀ ω ∉ E, CutUniformConvergenceOn univ (fun n θ => G n ω θ) F := by
  let hFin (θ : Θ) := hasFiniteValue_mono μ hFinH (hDom θ)
  let F (θ : Θ) := finiteValue em μ (f θ) (hf θ) (hFin θ)
  let G (n : ℕ) (ω : Ω) (θ : Θ) := cutAverage (fun i => f θ (T i ω)) n
  change ∃ E : Set Ω, ∃ hE : MeasurableSet E, ν.value E hE = 0 ∧
      ∀ ω ∉ E, CutUniformConvergenceOn univ (fun n θ => G n ω θ) F
  apply MeasureUniqueness.uniform_cut_limit_of_finiteApproximation_of_complete em ν hComplete
    (active := univ) (F := G) (limit := F)
  · intro θ _
    exact cutAverage_almostSure_converges_of_pairwiseIndependent_finiteValue ν
      (hf θ) (hmf θ) (hFin θ) hProb T hT hMap hind em
  · intro η hη
    obtain ⟨s,hs,hss⟩ := UniformSimpleApproximation.exists_rational_half hη
    obtain ⟨b,hb,hbb⟩ := UniformSimpleApproximation.exists_rational_half hs
    have hbs : b ≤ s := by rw [← hbb]; exact le_add_of_nonneg_right hb.le
    have hBudget : b+b+b ≤ η := by
      calc
        b+b+b = s+b := by rw [hbb]
        _ ≤ s+s := _root_.add_le_add le_rfl hbs
        _ = η := hss
    let hTail (N : ℕ) := hmH.integerTail em N
    obtain ⟨N,hN⟩ := finiteIntegerTruncation_error_small em μ hH hFinH hTail b hb
    let e := fun x => H x-relationalIntegerTruncation H N hTail em x
    have he (x : X) : 0 ≤ e x := sub_nonneg.mpr
      (finiteIntegerTruncation_nonnegative_le em hH hTail N x).2
    have hme : HasMeasurableCutLowerRays e := hmH.sub em (hmH.integerTruncate em hTail N)
    have hFe : HasFiniteValue μ e := hasFiniteValue_integerTruncationError em μ hH hFinH hTail N
    let Ie := finiteValue em μ e he hFe
    have hIe : Ie ≤ q b := hN N le_rfl
    obtain ⟨L,hL⟩ := hNets N b hb
    obtain ⟨E,hE,h0E,hGood⟩ := cutAverage_almostSure_converges_of_pairwiseIndependent_finiteValue
      ν he hme hFe hProb T hT hMap hind em
    refine ⟨L.map (fun t => ⟨t,trivial⟩),E,hE,h0E,fun ω hω => ?_⟩
    obtain ⟨M,hM⟩ := cutConvergesTo_iff_dist.mp (hGood ω hω) b hb
    refine ⟨max M 1,fun n hn θ _ => ?_⟩
    obtain ⟨t,ht,hClose⟩ := hL θ
    have hGlobal := local_net_global_error em hH (hf θ) (hf t) (hDom θ) (hDom t)
      hTail N (ofBase_le_iff.mpr hb.le) hClose
    have heAvg : cutAverage (fun i => e (T i ω)) n ≤ q b+q b :=
      (((cutDistanceData_dist_le_iff (ofBase_le_iff.mpr hb.le)).mp
        (hM n ((le_max_left _ _).trans hn))).1).trans (BracketedReal.add_le_add hIe le_rfl)
    have hPop := finiteValue_dist_le_of_const_add_error em μ hProb (hf θ) (hf t) he
      (hmf θ) (hmf t) hme (hFin θ) (hFin t) hFe (ofBase_le_iff.mpr hb.le) hGlobal
    have hEmp := average_dist_le_of_const_add_error (fun i => he (T i ω))
      (ofBase_le_iff.mpr hb.le) (fun i => hGlobal (T i ω)) ((le_max_right _ _).trans hn)
    have hBudgetC : q b+q b+q b ≤ q η := by
      rw [← ofBase_add,← ofBase_add]
      exact ofBase_le_iff.mpr hBudget
    refine ⟨⟨t,trivial⟩,List.mem_map.mpr ⟨t,ht,rfl⟩,?_,?_⟩
    · exact hEmp.trans ((BracketedReal.add_le_add heAvg le_rfl).trans hBudgetC)
    · rw [cutDistanceData.symmetric]
      exact hPop.trans ((BracketedReal.add_le_add hIe le_rfl).trans
        ((le_add_of_nonneg_right (ofBase_le_iff.mpr hb.le)).trans hBudgetC))

end PhiMeans.ChoiceFree.PHI1
