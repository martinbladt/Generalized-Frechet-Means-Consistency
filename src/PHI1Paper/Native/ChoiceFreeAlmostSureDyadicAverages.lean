module

public import PHI1Paper.Native.ChoiceFreeAlmostSureAverages
@[expose] public section

/-! # Almost-sure interpolation from positive dyadic multiples -/

open Set

namespace PhiMeans.ChoiceFree

open BracketedReal

variable {Ω : Type*}

/-- At sample size (j+1) times 2^k, the average deviates from its deterministic
target by at least the tolerance. -/
def dyadicAverageDeviation (f : ℕ → Ω → CutReal) (target : ℕ → CutReal)
    (ε : ConstructiveRational) (j k : ℕ) : Set Ω :=
  let n := (j + 1) * 2 ^ k
  {ω | ofBase ε ≤ cutAbs (cutAverage (fun i => f i ω) n - target n)}

/-- The dyadic sample size is at least its exponent. -/
theorem index_le_dyadic (j k : ℕ) : k ≤ (j + 1) * 2 ^ k := by
  have hk : k ≤ (2 : ℕ) ^ k := by
    induction k with
    | zero => exact Nat.zero_le _
    | succ k ih =>
      have hpos : 0 < (2 : ℕ) ^ k := Nat.pow_pos (by decide)
      rw [pow_succ]
      omega
  exact hk.trans (by
    have h := Nat.mul_le_mul_right ((2 : ℕ) ^ k) (Nat.succ_le_succ (Nat.zero_le j))
    rwa [Nat.one_mul] at h)

/-- The union of the infinitely-often deviation events over dyadic subsequences and tolerances. -/
def cutDyadicBadSet (f : ℕ → Ω → CutReal) (target : ℕ → CutReal) : Set Ω :=
  ⋃ j : ℕ, ⋃ s : ℕ, infinitelyOftenEvent (dyadicAverageDeviation f target (natReciprocal s) j)

theorem measurableSet_cutDyadicBadSet [MeasurableSpace Ω]
    (f : ℕ → Ω → CutReal) (target : ℕ → CutReal)
    (hmeas : ∀ s j k, MeasurableSet (dyadicAverageDeviation f target (natReciprocal s) j k))
    (decideEvent : ∀ s : Set Ω, MeasurableSet s → ∀ ω : Ω, Decidable (ω ∈ s)) :
    MeasurableSet (cutDyadicBadSet f target) :=
  MeasurableSpace.measurableSet_iUnion _ _ (fun j =>
    MeasurableSpace.measurableSet_iUnion _ _ (fun s => measurableSet_infinitelyOftenEvent (hmeas s j) decideEvent))

/-- The canonical dyadic exceptional set is null, and averages converge on its complement. -/
theorem cutAverage_almostSure_converges_of_dyadic_tails_on_compl [MeasurableSpace Ω]
    (μ : CutMeasure Ω) (f : ℕ → Ω → CutReal) (hf : ∀ i ω, 0 ≤ f i ω)
    (target : ℕ → CutReal) {center : CutReal} (hc : 0 ≤ center)
    (htarget : CutConvergesTo target center)
    (hmeas : ∀ s j k, MeasurableSet (dyadicAverageDeviation f target (natReciprocal s) j k))
    (decideEvent : ∀ s : Set Ω, MeasurableSet s → ∀ ω : Ω, Decidable (ω ∈ s))
    (htails : ∀ s j (ε : ConstructiveRational), 0 < ε → ∃ N : ℕ, ∀ n : ℕ,
      partialSum (fun k => μ.value (dyadicAverageDeviation f target (natReciprocal s) j (N + k))
        (hmeas s j (N + k))) n ≤ ofBase ε) :
    μ.value (cutDyadicBadSet f target) (measurableSet_cutDyadicBadSet f target hmeas decideEvent) = 0 ∧
      ∀ ω ∉ cutDyadicBadSet f target, CutConvergesTo (cutAverage (fun i => f i ω)) center := by
  let E j s := infinitelyOftenEvent (dyadicAverageDeviation f target (natReciprocal s) j)
  have hE (j s : ℕ) : MeasurableSet (E j s) :=
    measurableSet_infinitelyOftenEvent (hmeas s j) decideEvent
  have hzero (j s : ℕ) : μ.value (E j s) (hE j s) = 0 :=
    first_borelCantelli μ _ (hmeas s j) decideEvent (htails s j)
  let F j := ⋃ s, E j s
  have hF (j : ℕ) : MeasurableSet (F j) :=
    MeasurableSpace.measurableSet_iUnion _ _ (hE j)
  have hzeroF (j : ℕ) : μ.value (F j) (hF j) = 0 :=
    μ.value_iUnion_eq_zero (E j) (hE j) (fun s => decideEvent (E j s) (hE j s)) (hzero j)
  refine ⟨?_, ?_⟩
  · exact μ.value_iUnion_eq_zero F hF (fun j => decideEvent (F j) (hF j)) hzeroF
  intro ω hω
  apply cutAverage_converges_of_dyadic_multiples _ (fun i => hf i ω) hc
  intro j hj
  obtain ⟨j, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hj)
  intro ε hε
  let η := fieldRatio ε ((1 : ConstructiveRational) + 1)
  have hone : (0 : ConstructiveRational) < 1 := by decide
  have htwo : (0 : ConstructiveRational) < 1 + 1 := _root_.add_pos hone hone
  have hη : 0 < η := fieldRatio_pos hε htwo
  have hηε : η + η = ε := by
    simpa only [η, mul_add, mul_one] using fieldRatio_mul_cancel ε (1 + 1) htwo.ne'
  obtain ⟨s, hs⟩ := exists_mul_natReciprocal_lt 1 hη
  have hsη : natReciprocal s ≤ η :=
    (one_mul (natReciprocal s)).symm.le.trans (hs s (Nat.le_refl _)).le
  have hnot : ω ∉ E j s := fun h =>
    hω (Set.mem_iUnion.mpr ⟨j, Set.mem_iUnion.mpr ⟨s, h⟩⟩)
  obtain ⟨N, hN⟩ := eventually_not_mem_of_not_mem_infinitelyOftenEvent (hmeas s j) decideEvent hnot
  obtain ⟨A, hA⟩ := htarget η hη
  refine ⟨max N A, fun k hk => ?_⟩
  let n := (j + 1) * 2 ^ k
  have hn : A ≤ n := ((le_max_right N A).trans hk).trans (index_le_dyadic j k)
  have hδ : cutAbs (cutAverage (fun i => f i ω) n - target n) ≤ ofBase (natReciprocal s) :=
    FiniteMeasurablePartition.cut_le_of_not_ge (hN k ((le_max_left N A).trans hk))
  have hdist : (cutDistanceData (Q := ConstructiveRational)).dist
      (cutAverage (fun i => f i ω) n) (target n) ≤ ofBase η :=
    hδ.trans (ofBase_le_iff.mpr hsη)
  have he := (cutDistanceData_dist_le_iff (ofBase_le_iff.mpr hη.le)).mp hdist
  have hsum (x : CutReal) : (x + ofBase η) + ofBase η = x + ofBase ε := by
    rw [BracketedReal.add_assoc, ← ofBase_add, hηε]
  refine ⟨?_, ?_⟩
  · exact he.1.trans ((BracketedReal.add_le_add (hA n hn).1 (BracketedReal.le_refl _)).trans_eq (hsum _))
  · exact (hA n hn).2.trans ((BracketedReal.add_le_add he.2 (BracketedReal.le_refl _)).trans_eq (hsum _))

/-- Small tails for the dyadic deviation probabilities imply almost-sure
convergence through all sample sizes. The deterministic targets may vary,
provided they converge to the indicated center. -/
theorem cutAverage_almostSure_converges_of_dyadic_tails [MeasurableSpace Ω]
    (μ : CutMeasure Ω) (f : ℕ → Ω → CutReal) (hf : ∀ i ω, 0 ≤ f i ω)
    (target : ℕ → CutReal) {center : CutReal} (hc : 0 ≤ center)
    (htarget : CutConvergesTo target center)
    (hmeas : ∀ s j k, MeasurableSet (dyadicAverageDeviation f target (natReciprocal s) j k))
    (decideEvent : ∀ s : Set Ω, MeasurableSet s → ∀ ω : Ω, Decidable (ω ∈ s))
    (htails : ∀ s j (ε : ConstructiveRational), 0 < ε → ∃ N : ℕ, ∀ n : ℕ,
      partialSum (fun k => μ.value (dyadicAverageDeviation f target (natReciprocal s) j (N + k))
        (hmeas s j (N + k))) n ≤ ofBase ε) :
    ∃ (bad : Set Ω) (hbad : MeasurableSet bad), μ.value bad hbad = 0 ∧
      ∀ ω ∉ bad, CutConvergesTo (cutAverage (fun i => f i ω)) center :=
  ⟨cutDyadicBadSet f target, measurableSet_cutDyadicBadSet f target hmeas decideEvent,
    cutAverage_almostSure_converges_of_dyadic_tails_on_compl μ f hf target hc htarget hmeas decideEvent htails⟩

end PhiMeans.ChoiceFree
