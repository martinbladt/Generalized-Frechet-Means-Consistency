module

public import PHI1Paper.Native.ChoiceFreeCutCanonicalBracketLaw
public import PHI1Paper.Native.ChoiceFreeCutRationalAveragePresentation
@[expose] public section

/-! # A canonical-event law from finite approximations by actual parameters

UNVERIFIED CANDIDATE. This removes the need to construct integrable upper
and lower bracket endpoint functions. One tail test per accuracy suffices.
Even target integral representations may be existential, independently for
each parameter; their actual scalar values are supplied. Scalar strong laws
and finite-time uniform deviation measurability remain hypotheses.
-/
namespace PhiMeans.ChoiceFree.MeasureUniqueness

open Set BracketedReal
set_option autoImplicit false
local notation "C" => CutReal
local notation "Q" => ConstructiveRational
local notation "q" => (ofBase : Q → C)
private local instance (priority := 2000) : IsOrderedRing Q :=
  BracketedReal.orderedRingOfStrictLinearOrder
private local instance : IsOrderedRing C := FiniteMeasurablePartition.cutOrderedRing

variable {Ω Θ : Type*} [MeasurableSpace Ω]

private theorem finite_approx_threshold {ι : Type*} {P : ℕ → ι → Prop} (L : List ι)
    (h : ∀ i ∈ L, ∃ N : ℕ, ∀ n ≥ N, P n i) :
    ∃ N : ℕ, ∀ n ≥ N, ∀ i ∈ L, P n i := by
  induction L with
  | nil => exact ⟨0,fun _ _ _ hi => (List.not_mem_nil hi).elim⟩
  | cons i L ih =>
    obtain ⟨A,hA⟩ := h i List.mem_cons_self
    obtain ⟨B,hB⟩ := ih (fun j hj => h j (List.mem_cons_of_mem _ hj))
    refine ⟨max A B,fun n hn j hj => ?_⟩
    rcases List.mem_cons.mp hj with rfl | hj
    · exact hA n ((le_max_left A B).trans hn)
    · exact hB n ((le_max_right A B).trans hn) j hj

private theorem exists_small_thrice {ε : Q} (hε : 0 < ε) :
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

/-- The uniform-law conclusion follows directly from finite actual
parameter lists and an eventual oscillation estimate at each accuracy.
The auxiliary null exception for that estimate is only existential. -/
theorem exists_nullCover_uniformDeviation_of_finiteApproximation
    (em : ∀ P : Prop, P ∨ ¬ P) (ν : CutMeasure Ω)
    {active : Set Θ} {F : ℕ → Ω → Θ → C} {limit : Θ → C}
    (hpoint : ∀ θ ∈ active, ∃ E : Set Ω, ∃ hE : MeasurableSet E,
      ν.value E hE = 0 ∧ ∀ ω ∉ E, CutConvergesTo (fun n => F n ω θ) (limit θ))
    (hApprox : ∀ η : Q, 0 < η → ∃ L : List active,
      ∃ E : Set Ω, ∃ hE : MeasurableSet E, ν.value E hE = 0 ∧
      ∀ ω ∉ E, ∃ N : ℕ, ∀ n ≥ N, ∀ θ ∈ active, ∃ t ∈ L,
        cutDistanceData.dist (F n ω θ) (F n ω t.val) ≤ q η ∧
        cutDistanceData.dist (limit t.val) (limit θ) ≤ q η)
    (ε : Q) (hε : 0 < ε) :
    ∃ E : Set Ω, ∃ hE : MeasurableSet E,
      ν.value E hE = 0 ∧ infinitelyOftenEvent (uniformDeviationEvent active F limit ε) ⊆ E := by
  obtain ⟨η,hη,hBudget⟩ := exists_small_thrice hε
  obtain ⟨L,E,hE,h0E,hLocal⟩ := hApprox η hη
  let P (ω : Ω) (t : active) := CutConvergesTo (fun n => F n ω t.val) (limit t.val)
  obtain ⟨H,hH,h0H,hgood⟩ := exists_nullCover_for_list em ν L P
    (fun t _ => hpoint t.val t.property)
  refine ⟨E ∪ H,measurableSet_union hE hH,value_union_zero_of_em em ν hE hH h0E h0H,?_⟩
  intro ω hω
  rcases em (ω ∈ E ∪ H) with hin | hout
  · exact hin
  · obtain ⟨A,hA⟩ := hLocal ω (fun h => hout (Or.inl h))
    obtain ⟨B,hB⟩ := finite_approx_threshold L
      (P := fun n t => cutDistanceData.dist (F n ω t.val) (limit t.val) ≤ q η)
      (fun t ht => cutConvergesTo_iff_dist.mp (hgood ω (fun h => hout (Or.inr h)) t ht) η hη)
    let N := max A B
    have hbound (n : ℕ) (hn : N ≤ n) (θ : Θ) (hθ : θ ∈ active) :
        cutDistanceData.dist (F n ω θ) (limit θ) ≤ q ε := by
      obtain ⟨t,ht,h₁,h₃⟩ := hA n ((le_max_left A B).trans hn) θ hθ
      have h₂ := hB n ((le_max_right A B).trans hn) t ht
      calc
        _ ≤ (cutDistanceData.dist (F n ω θ) (F n ω t.val)+
              cutDistanceData.dist (F n ω t.val) (limit t.val))+
              cutDistanceData.dist (limit t.val) (limit θ) :=
          (cutDistanceData.triangle _ (limit t.val) _).trans
            (BracketedReal.add_le_add (cutDistanceData.triangle _ (F n ω t.val) _) le_rfl)
        _ ≤ (q η+q η)+q η := BracketedReal.add_le_add (BracketedReal.add_le_add h₁ h₂) h₃
        _ = q (η+η+η) := by rw [ofBase_add,ofBase_add]
        _ ≤ q ε := ofBase_le_iff.mpr hBudget
    obtain ⟨j,hj⟩ := Set.mem_iUnion.mp (hω N)
    obtain ⟨θ,hθ,hbad⟩ := hj
    exact (hbad (hbound (N+j) (Nat.le_add_right N j) θ hθ)).elim

/-- Selector-free uniform law from eventual finite approximations. The
canonical failure events, not selected finite-cover exceptions, form the
countable measurable union. -/
theorem uniform_cut_limit_of_existential_finiteApproximation
    (em : ∀ P : Prop, P ∨ ¬ P) (ν : CutMeasure Ω)
    {active : Set Θ} {F : ℕ → Ω → Θ → C} {limit : Θ → C}
    (hpoint : ∀ θ ∈ active, ∃ E : Set Ω, ∃ hE : MeasurableSet E,
      ν.value E hE = 0 ∧ ∀ ω ∉ E, CutConvergesTo (fun n => F n ω θ) (limit θ))
    (hApprox : ∀ η : Q, 0 < η → ∃ L : List active,
      ∃ E : Set Ω, ∃ hE : MeasurableSet E, ν.value E hE = 0 ∧
      ∀ ω ∉ E, ∃ N : ℕ, ∀ n ≥ N, ∀ θ ∈ active, ∃ t ∈ L,
        cutDistanceData.dist (F n ω θ) (F n ω t.val) ≤ q η ∧
        cutDistanceData.dist (limit t.val) (limit θ) ≤ q η)
    (hMeas : ∀ k n : ℕ, MeasurableSet (uniformDeviationEvent active F limit (natReciprocal k) n)) :
    ∃ E : Set Ω, ∃ hE : MeasurableSet E, ν.value E hE = 0 ∧
      ∀ ω ∉ E, CutUniformConvergenceOn active (fun n θ => F n ω θ) limit := by
  let B (k : ℕ) := infinitelyOftenEvent (uniformDeviationEvent active F limit (natReciprocal k))
  have hB (k : ℕ) : MeasurableSet (B k) := measurable_infinitelyOften_of_em em _ (hMeas k)
  have hZ : ν.value (⋃ k, B k) (MeasurableSpace.measurableSet_iUnion _ B hB) = 0 :=
    canonicalNullUnion_of_pointwise_nullCover em ν B hB (fun k =>
      exists_nullCover_uniformDeviation_of_finiteApproximation em ν hpoint hApprox
        (natReciprocal k) (natReciprocal_pos k))
  refine ⟨⋃ k, B k,MeasurableSpace.measurableSet_iUnion _ B hB,hZ,?_⟩
  intro ω hω ε hε
  obtain ⟨k,hk⟩ := exists_mul_natReciprocal_lt 1 hε
  have hkε : natReciprocal k ≤ ε := by
    simpa only [one_mul] using (hk k le_rfl).le
  have hOutside : ω ∉ B k := fun h => hω (Set.mem_iUnion.mpr ⟨k,h⟩)
  obtain ⟨N,hN⟩ := eventually_not_mem_infinitelyOften_of_em em
    (uniformDeviationEvent active F limit (natReciprocal k)) hOutside
  refine ⟨N,fun n hn θ hθ => ?_⟩
  have he : cutDistanceData.dist (F n ω θ) (limit θ) ≤ q (natReciprocal k) := by
    rcases em (cutDistanceData.dist (F n ω θ) (limit θ) ≤ q (natReciprocal k)) with h | h
    · exact h
    · exact (hN n hn ⟨θ,hθ,h⟩).elim
  exact he.trans (ofBase_le_iff.mpr hkε)

section Integrable
variable {X : Type*} [MeasurableSpace X] {μ : CutMeasure X}

private def approxConstant (c : C) : SimpleL1Representation μ (fun _ : X => c) :=
  (UniformSimpleApproximation.const c).toSimpleL1Representation μ

private theorem approxConstant_integral (c : C) :
    (approxConstant (μ := μ) c).integral = c*μ.total := by
  rw [approxConstant,UniformSimpleApproximation.integral_toSimpleL1Representation,
    UniformSimpleApproximation.integral_const]

private theorem approximation_integral_upper (hprob : μ.total = 1)
    {f g W : X → C} (Af : SimpleL1Representation μ f) (Ag : SimpleL1Representation μ g)
    (AW : SimpleL1Representation μ W) (e : C)
    (h : ∀ y, f y ≤ g y+e+W y) :
    Af.integral ≤ Ag.integral+e+AW.integral := by
  have hI := Af.integral_mono ((Ag.add (approxConstant e)).add AW) h
  rw [SimpleL1Representation.integral_add,SimpleL1Representation.integral_add,
    approxConstant_integral,hprob,mul_one] at hI
  exact hI

private theorem approximation_average_add (f g : ℕ → C) (n : ℕ) :
    cutAverage (fun i => f i+g i) n = cutAverage f n+cutAverage g n := by
  have H (j : ℕ) : partialSum (fun i => f i+g i) j = partialSum f j+partialSum g j := by
    induction j with
    | zero => simp only [partialSum,BracketedReal.zero_add]
    | succ j ih => rw [partialSum,partialSum,partialSum,ih]; abel
  simp only [cutAverage,H,add_mul]

private theorem approximation_average_upper {f g W : X → C} (e : C)
    (h : ∀ y, f y ≤ g y+e+W y) (sample : ℕ → X) {n : ℕ} (hn : 0 < n) :
    cutAverage (fun i => f (sample i)) n ≤
      cutAverage (fun i => g (sample i)) n+e+cutAverage (fun i => W (sample i)) n := by
  calc
    _ ≤ cutAverage (fun i => (g (sample i)+e)+W (sample i)) n :=
      cutAverage_mono (fun i => h (sample i)) n
    _ = _ := by
      rw [approximation_average_add,approximation_average_add,cutAverage_const_of_pos e hn]

/-- One actual finite list and one represented tail-error observable
per accuracy suffice. No all-parameter family of L1 representations,
no represented bracket endpoints and no chosen sequence of nets are
assumed. `limit` is the supplied actual population value function. -/
theorem uniform_cutAverage_of_existential_localApproximations
    (em : ∀ P : Prop, P ∨ ¬ P) (ν : CutMeasure Ω) (hprob : μ.total = 1)
    {active : Set Θ} {f : Θ → X → C} {limit : Θ → C}
    (hRep : ∀ θ ∈ active, ∃ A : SimpleL1Representation μ (f θ), A.integral = limit θ)
    (T : ℕ → Ω → X)
    (hLaw : ∀ g : X → C, ∀ A : SimpleL1Representation μ g,
      ∃ E : Set Ω, ∃ hE : MeasurableSet E, ν.value E hE = 0 ∧
      ∀ ω ∉ E, CutConvergesTo (fun n => cutAverage (fun i => g (T i ω)) n) A.integral)
    (hLocal : ∀ η : Q, 0 < η → ∃ L : List active, ∃ W : X → C,
      ∃ AW : SimpleL1Representation μ W, (∀ y, 0 ≤ W y) ∧ AW.integral ≤ q η ∧
      ∀ θ ∈ active, ∃ t ∈ L, ∀ y, f θ y ≤ f t.val y+q η+W y ∧
        f t.val y ≤ f θ y+q η+W y)
    (hMeas : ∀ k n : ℕ, MeasurableSet (uniformDeviationEvent active
      (fun n ω θ => cutAverage (fun i => f θ (T i ω)) n) limit (natReciprocal k) n)) :
    ∃ E : Set Ω, ∃ hE : MeasurableSet E, ν.value E hE = 0 ∧
      ∀ ω ∉ E, CutUniformConvergenceOn active
        (fun n θ => cutAverage (fun i => f θ (T i ω)) n) limit := by
  refine uniform_cut_limit_of_existential_finiteApproximation em ν (F :=
    fun n ω θ => cutAverage (fun i => f θ (T i ω)) n) ?_ ?_ hMeas
  · intro θ hθ
    obtain ⟨A,hA⟩ := hRep θ hθ
    rw [← hA]
    exact hLaw (f θ) A
  · intro ε hε
    obtain ⟨η,hη,hBudget⟩ := exists_small_thrice hε
    obtain ⟨L,W,AW,_,hSmall,hL⟩ := hLocal η hη
    obtain ⟨E,hE,h0E,hW⟩ := hLaw W AW
    refine ⟨L,E,hE,h0E,fun ω hω => ?_⟩
    obtain ⟨N,hN⟩ := cutConvergesTo_iff_dist.mp (hW ω hω) η hη
    refine ⟨max 1 N,fun n hn θ hθ => ?_⟩
    have hnPos : 0 < n := (Nat.zero_lt_succ 0).trans_le ((le_max_left 1 N).trans hn)
    have hη₀ : (0 : C) ≤ q η := ofBase_le_iff.mpr hη.le
    have hTail : cutAverage (fun i => W (T i ω)) n ≤ q η+q η :=
      ((cutDistanceData_dist_le_iff hη₀).mp (hN n ((le_max_right 1 N).trans hn))).1.trans
        (BracketedReal.add_le_add hSmall le_rfl)
    obtain ⟨t,ht,hpt⟩ := hL θ hθ
    obtain ⟨Af,hAf⟩ := hRep θ hθ
    obtain ⟨Ag,hAg⟩ := hRep t.val t.property
    have hThree : q η+(q η+q η) ≤ q ε := by
      rw [← BracketedReal.add_assoc,← ofBase_add,← ofBase_add]
      exact ofBase_le_iff.mpr hBudget
    have hTwo : q η+q η ≤ q ε :=
      (le_add_of_nonneg_left hη₀).trans hThree
    refine ⟨t,ht,?_,?_⟩
    · apply (cutDistanceData_dist_le_iff (ofBase_le_iff.mpr hε.le)).mpr
      constructor
      · calc
          _ ≤ cutAverage (fun i => f t.val (T i ω)) n+q η+
              cutAverage (fun i => W (T i ω)) n :=
            approximation_average_upper (q η) (fun y => (hpt y).1) _ hnPos
          _ ≤ _ := by
            rw [BracketedReal.add_assoc]
            exact BracketedReal.add_le_add le_rfl
              ((BracketedReal.add_le_add le_rfl hTail).trans hThree)
      · calc
          _ ≤ cutAverage (fun i => f θ (T i ω)) n+q η+
              cutAverage (fun i => W (T i ω)) n :=
            approximation_average_upper (q η) (fun y => (hpt y).2) _ hnPos
          _ ≤ _ := by
            rw [BracketedReal.add_assoc]
            exact BracketedReal.add_le_add le_rfl
              ((BracketedReal.add_le_add le_rfl hTail).trans hThree)
    · apply (cutDistanceData_dist_le_iff (ofBase_le_iff.mpr hε.le)).mpr
      constructor
      · rw [← hAg,← hAf]
        calc
          _ ≤ Af.integral+q η+AW.integral :=
            approximation_integral_upper hprob Ag Af AW (q η) (fun y => (hpt y).2)
          _ ≤ _ := by
            rw [BracketedReal.add_assoc]
            exact BracketedReal.add_le_add le_rfl
              ((BracketedReal.add_le_add le_rfl hSmall).trans hTwo)
      · rw [← hAg,← hAf]
        calc
          _ ≤ Ag.integral+q η+AW.integral :=
            approximation_integral_upper hprob Af Ag AW (q η) (fun y => (hpt y).1)
          _ ≤ _ := by
            rw [BracketedReal.add_assoc]
            exact BracketedReal.add_le_add le_rfl
              ((BracketedReal.add_le_add le_rfl hSmall).trans hTwo)

end Integrable
end PhiMeans.ChoiceFree.MeasureUniqueness
