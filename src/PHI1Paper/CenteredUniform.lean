module

public import PHI1Paper.CenteredIntegral

@[expose] public section

/-! Signed uniform laws on canonical measurable cores, not envelope-level
cores. Source candidate: kernel and strict transitive replay required. -/
namespace PhiMeans.ChoiceFree.PHI1
open Set BracketedReal ExtendedCutIntegral
set_option autoImplicit false
local notation "C" => CutReal
local notation "Q" => ConstructiveRational
local notation "q" => (ofBase : Q → C)
private local instance (priority := 2000) : IsOrderedRing Q :=
  BracketedReal.orderedRingOfStrictLinearOrder
private local instance (priority := 2000) : NoMaxOrder Q :=
  ⟨fun a => ⟨a+1,lt_add_of_pos_right a ConstructiveRational.zero_lt_fraction_one⟩⟩
private local instance : IsOrderedRing C := FiniteMeasurablePartition.cutOrderedRing

variable {X Ω Θ : Type*} [MeasurableSpace X] [MeasurableSpace Ω]

/-- Signed integrands dominated in absolute value by H differ by at most
2H. On a given measurable core replace this bound by the local error. -/
theorem signed_local_net_global_error (em : ∀ P : Prop, P ∨ ¬ P)
    {f g H : X → C} (hH : ∀ x, 0 ≤ H x)
    (hf : ∀ x, cutAbs (f x) ≤ H x) (hg : ∀ x, cutAbs (g x) ≤ H x)
    (K : Set X) (hK : MeasurableSet K) {b : C} (hb : 0 ≤ b)
    (hLocal : ∀ x ∈ K, cutDistanceData.dist (f x) (g x) ≤ b) :
    ∀ x, cutDistanceData.dist (f x) (g x) ≤
      cutRelationalRestrict em Kᶜ hK.compl (fun x => H x+H x) x+b := by
  intro x
  rcases em (x ∈ K) with hx | hx
  · rw [cutRelationalRestrict_not_mem em Kᶜ hK.compl (fun x => H x+H x)
      (fun h => h hx),_root_.zero_add]
    exact hLocal x hx
  · rw [cutRelationalRestrict_mem em Kᶜ hK.compl (fun x => H x+H x) hx]
    have hD : cutDistanceData.dist (f x) (g x) ≤ H x+H x := by
      change cutAbs (f x-g x) ≤ _
      rw [sub_eq_add_neg]
      exact (cutAbs_add_le _ _).trans
        (BracketedReal.add_le_add (hf x) (by rw [cutAbs_neg]; exact hg x))
    exact hD.trans (le_add_of_nonneg_right hb)

/-- Uniform strong law for a signed class under an actual absolute lower
moment, with finite local nets on each member of a measurable exhaustion.
The exceptional event is combined canonically using sample completeness. -/
theorem uniform_signedFiniteValue_of_coreNets
    (em : ∀ P : Prop, P ∨ ¬ P) (μ : CutMeasure X) (ν : CutMeasure Ω)
    (hProb : μ.total = 1) (hComplete : MeasureUniqueness.IsCompleteCutMeasure ν)
    (H : X → C) (hH : ∀ x, 0 ≤ H x) (hmH : HasMeasurableCutLowerRays H)
    (hFinH : HasFiniteValue μ H) (f : Θ → X → C)
    (hmf : ∀ θ, HasMeasurableCutLowerRays (f θ))
    (hDom : ∀ θ x, cutAbs (f θ x) ≤ H x)
    (K : ℕ → Set X) (hK : ∀ k, MeasurableSet (K k))
    (hMono : ∀ ⦃i j : ℕ⦄, i ≤ j → K i ⊆ K j) (hExhaust : (⋃ k, K k) = univ)
    (hNets : ∀ k : ℕ, ∀ b : Q, 0 < b → ∃ L : List Θ, ∀ θ : Θ, ∃ t ∈ L,
      ∀ x ∈ K k, cutDistanceData.dist (f θ x) (f t x) ≤ q b)
    (T : ℕ → Ω → X) (hT : ∀ k, Measurable (T k))
    (hMap : ∀ k, ν.map (T k) (hT k) = μ)
    (hind : ∀ i j, i ≠ j → CutEventIndependent ν (hT i) (hT j)) :
    let hFin (θ : Θ) := hasFiniteValue_mono μ hFinH (hDom θ)
    let F (θ : Θ) := signedFiniteValue em μ (f θ) (hFin θ)
    let G (n : ℕ) (ω : Ω) (θ : Θ) := cutAverage (fun i => f θ (T i ω)) n
    ∃ E : Set Ω, ∃ hE : MeasurableSet E, ν.value E hE = 0 ∧
      ∀ ω ∉ E, CutUniformConvergenceOn univ (fun n θ => G n ω θ) F := by
  let hFin (θ : Θ) := hasFiniteValue_mono μ hFinH (hDom θ)
  let F (θ : Θ) := signedFiniteValue em μ (f θ) (hFin θ)
  let G (n : ℕ) (ω : Ω) (θ : Θ) := cutAverage (fun i => f θ (T i ω)) n
  change ∃ E : Set Ω, ∃ hE : MeasurableSet E, ν.value E hE = 0 ∧
    ∀ ω ∉ E, CutUniformConvergenceOn univ (fun n θ => G n ω θ) F
  apply MeasureUniqueness.uniform_cut_limit_of_finiteApproximation_of_complete em ν hComplete
    (active := univ) (F := G) (limit := F)
  · intro θ _
    exact cutAverage_almostSure_converges_of_pairwiseIndependent_signedFiniteValue ν
      (hmf θ) (hFin θ) hProb T hT hMap hind em
  · intro η hη
    obtain ⟨s,hs,hss⟩ := UniformSimpleApproximation.exists_rational_half hη
    obtain ⟨b,hb,hbb⟩ := UniformSimpleApproximation.exists_rational_half hs
    have hbs : b ≤ s := by rw [← hbb]; exact le_add_of_nonneg_right hb.le
    have hBudget : b+b+b ≤ η := by
      calc
        b+b+b = s+b := by rw [hbb]
        _ ≤ s+s := _root_.add_le_add le_rfl hbs
        _ = η := hss
    let W := fun x => H x+H x
    have hW (x : X) : 0 ≤ W x := _root_.add_nonneg (hH x) (hH x)
    have hmW : HasMeasurableCutLowerRays W := hmH.add em hmH
    let hFW := hasFiniteValue_add em μ hH hH (hmH.thresholds em) (hmH.thresholds em) hFinH hFinH
    obtain ⟨N,hN⟩ := finiteTail_small_of_exhaustion em μ hW hmW hFW K hK hMono hExhaust hb
    let e := cutRelationalRestrict em (K N)ᶜ (hK N).compl W
    have he (x : X) : 0 ≤ e x := (finiteRestrict_nonnegative_le em hW (K N)ᶜ (hK N).compl x).1
    have hme : HasMeasurableCutLowerRays e := hmW.restrict em (K N)ᶜ (hK N).compl
    let hFe := finiteRestrict_finite em μ hW hFW (K N)ᶜ (hK N).compl
    let Ie := finiteValue em μ e he hFe
    have hIe : Ie ≤ q b := hN N le_rfl
    obtain ⟨L,hL⟩ := hNets N b hb
    obtain ⟨E,hE,h0E,hGood⟩ := cutAverage_almostSure_converges_of_pairwiseIndependent_finiteValue
      ν he hme hFe hProb T hT hMap hind em
    refine ⟨L.map (fun t => ⟨t,trivial⟩),E,hE,h0E,fun ω hω => ?_⟩
    obtain ⟨M,hM⟩ := cutConvergesTo_iff_dist.mp (hGood ω hω) b hb
    refine ⟨max M 1,fun n hn θ _ => ?_⟩
    obtain ⟨t,ht,hClose⟩ := hL θ
    have hGlobal := signed_local_net_global_error em hH (hDom θ) (hDom t)
      (K N) (hK N) (ofBase_le_iff.mpr hb.le) hClose
    have heAvg : cutAverage (fun i => e (T i ω)) n ≤ q b+q b :=
      (((cutDistanceData_dist_le_iff (ofBase_le_iff.mpr hb.le)).mp
        (hM n ((le_max_left _ _).trans hn))).1).trans (BracketedReal.add_le_add hIe le_rfl)
    have hPop := signedValue_dist_le_of_const_add_error em μ hProb (hmf θ) (hmf t)
      hH hmH hFinH (hDom θ) (hDom t) he hme hFe (ofBase_le_iff.mpr hb.le) hGlobal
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
