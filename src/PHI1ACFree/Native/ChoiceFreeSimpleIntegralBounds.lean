module

public import PHI1ACFree.Native.ChoiceFreeSimpleIntegral
public import PHI1ACFree.Native.ChoiceFreeCutReciprocal
public import PHI1ACFree.Native.ChoiceFreeCutDistance
@[expose] public section

/-! # Positivity and tail bounds for finite simple integrals -/

open Set

namespace PhiMeans.ChoiceFree.FiniteMeasurablePartition

variable {X R : Type*} [MeasurableSpace X] {n : ℕ}

private def selectedCell (P : FiniteMeasurablePartition X n) (mask : Fin n → Bool) (i : Fin n) : Set X :=
  if mask i = true then P.cell i else ∅

/-- An event obtained by retaining the cells indicated by a Boolean mask. -/
def selectedEvent (P : FiniteMeasurablePartition X n) (mask : Fin n → Bool) : Set X :=
  ⋃ i, P.selectedCell mask i

private theorem selectedCell_subset (P : FiniteMeasurablePartition X n) (mask : Fin n → Bool)
    (i : Fin n) : P.selectedCell mask i ⊆ P.cell i := by
  intro x hx
  unfold selectedCell at hx
  split at hx
  · exact hx
  · exact False.elim hx

private theorem measurable_selectedCell (P : FiniteMeasurablePartition X n) (mask : Fin n → Bool)
    (i : Fin n) : MeasurableSet (P.selectedCell mask i) := by
  unfold selectedCell
  split
  · exact P.measurable_cell i
  · exact MeasurableSet.empty

theorem measurableSet_selectedEvent (P : FiniteMeasurablePartition X n) (mask : Fin n → Bool) :
    MeasurableSet (P.selectedEvent mask) :=
  measurableSet_iUnion_fin _ (P.measurable_selectedCell mask)

/-- The selected event's mass is the sum of the retained cell masses. -/
theorem value_selectedEvent [AddCommMonoid R] [PartialOrder R] [IsOrderedAddMonoid R]
    (μ : FiniteOrderedMeasure X R) (P : FiniteMeasurablePartition X n) (mask : Fin n → Bool) :
    μ.value (P.selectedEvent mask) (P.measurableSet_selectedEvent mask) =
      sumFin (fun i => if mask i = true then μ.value (P.cell i) (P.measurable_cell i) else 0) := by
  have hd : Pairwise (fun i j => DisjointEvents (P.selectedCell mask i) (P.selectedCell mask j)) :=
    fun i j h x hx hy => P.disjoint_cells h x (P.selectedCell_subset mask i hx)
      (P.selectedCell_subset mask j hy)
  refine (μ.value_iUnion_fin_of_disjoint (P.selectedCell mask) (P.measurable_selectedCell mask) hd).trans ?_
  apply sumFin_congr
  intro i
  by_cases h : mask i = true
  · exact (μ.value_congr (if_pos h) _ _).trans (if_pos h).symm
  · exact (μ.value_congr (if_neg h) _ _).trans
      (μ.value_empty.trans (if_neg h).symm)

section OrderedSemiring

variable [Semiring R] [PartialOrder R] [IsOrderedRing R]

theorem integral_mono (μ : FiniteOrderedMeasure X R) (P : FiniteMeasurablePartition X n)
    {a b : Fin n → R} (h : ∀ i, a i ≤ b i) : P.integral μ a ≤ P.integral μ b :=
  sumFin_le_sumFin (fun i => mul_le_mul_of_nonneg_right (h i) (μ.nonnegative _ _))

theorem integral_nonneg (μ : FiniteOrderedMeasure X R) (P : FiniteMeasurablePartition X n)
    {a : Fin n → R} (ha : ∀ i, 0 ≤ a i) : 0 ≤ P.integral μ a :=
  (P.integral_zero μ).symm.trans_le (P.integral_mono μ ha)

/-- Multiplying the mass above a threshold by that threshold gives a lower bound for
the integral. The mask only needs to retain cells whose coefficient is at least the threshold. -/
theorem markov_selected (μ : FiniteOrderedMeasure X R) (P : FiniteMeasurablePartition X n)
    (a : Fin n → R) (mask : Fin n → Bool) (c : R) (ha : ∀ i, 0 ≤ a i)
    (hmask : ∀ i, mask i = true → c ≤ a i) :
    c * μ.value (P.selectedEvent mask) (P.measurableSet_selectedEvent mask) ≤ P.integral μ a := by
  rw [P.value_selectedEvent μ mask, ← sumFin_mul_left]
  apply sumFin_le_sumFin
  intro i
  by_cases h : mask i = true
  · rw [if_pos h]
    exact mul_le_mul_of_nonneg_right (hmask i h) (μ.nonnegative _ _)
  · rw [if_neg h, mul_zero]
    exact mul_nonneg (ha i) (μ.nonnegative _ _)

omit [Semiring R] [IsOrderedRing R] in
private theorem selectedEvent_eq_upperTail {P : FiniteMeasurablePartition X n}
    {a : Fin n → R} {f : X → R} (hf : P.Represents a f)
    {mask : Fin n → Bool} {c : R} (hmask : ∀ i, mask i = true ↔ c ≤ a i) :
    P.selectedEvent mask = {x | c ≤ f x} := by
  apply Set.ext
  intro x
  constructor
  · intro hx
    obtain ⟨i, hi⟩ := Set.mem_iUnion.mp hx
    have h : mask i = true := by
      by_cases hh : mask i = true
      · exact hh
      · have he : P.selectedCell mask i = ∅ := if_neg hh
        exact (he ▸ hi : x ∈ (∅ : Set X)).elim
    change c ≤ f x
    rw [hf i x (P.selectedCell_subset mask i hi)]
    exact (hmask i).mp h
  · intro hx
    obtain ⟨i, hi⟩ := P.covers x
    have h : mask i = true := (hmask i).mpr (hf i x hi ▸ hx)
    have he : P.selectedCell mask i = P.cell i := if_pos h
    exact Set.mem_iUnion.mpr ⟨i, he.symm ▸ hi⟩

/-- The upper tail of a simple function is measurable, with its un-divided Markov bound,
whenever the threshold comparisons of the finite list of coefficients are given. -/
theorem markov_upperTail (μ : FiniteOrderedMeasure X R) {P : FiniteMeasurablePartition X n}
    {a : Fin n → R} {f : X → R} (hf : P.Represents a f) (ha : ∀ i, 0 ≤ a i)
    {mask : Fin n → Bool} {c : R} (hmask : ∀ i, mask i = true ↔ c ≤ a i) :
    ∃ htail : MeasurableSet {x | c ≤ f x},
      c * μ.value {x | c ≤ f x} htail ≤ P.integral μ a := by
  have he := selectedEvent_eq_upperTail hf hmask
  let htail : MeasurableSet {x | c ≤ f x} := he ▸ P.measurableSet_selectedEvent mask
  refine ⟨htail, ?_⟩
  have hmass := μ.value_congr he (P.measurableSet_selectedEvent mask) htail
  rw [← hmass]
  exact P.markov_selected μ a mask c ha (fun i => (hmask i).mp)

end OrderedSemiring

private local instance : ZeroLEOneClass CutReal where
  zero_le_one :=
    BracketedReal.ofBase_le_iff.mpr (zero_le_one : (0 : ConstructiveRational) ≤ 1)

/-- Ordered-ring operations on constructive cuts, with no global instance registration. -/
theorem cutOrderedRing : IsOrderedRing CutReal :=
  IsOrderedRing.of_mul_nonneg fun x y hx hy =>
    (BracketedReal.signedMul_eq_mulNonneg hx hy).symm ▸
      BracketedReal.mulNonneg_nonneg x y hx hy

private local instance : IsOrderedRing CutReal := cutOrderedRing

theorem cut_le_of_not_ge {x y : CutReal} (h : ¬ y ≤ x) : x ≤ y := by
  intro q hq
  obtain ⟨r, hqr, hr⟩ := x.rounded hq
  exact (y.located hqr).elim id (fun hyr =>
    (h (fun t ht => x.downward (y.lt_of_lower_of_not_lower ht hyr).le hr)).elim)

/-- Squaring the cut absolute value gives the same square as squaring the cut itself. -/
theorem cutAbs_sq (x : CutReal) : BracketedReal.cutAbs x ^ 2 = x ^ 2 := by
  apply BracketedReal.eq_of_not_not_eq
  intro h
  have hn : ¬ x ≤ 0 := by
    intro hx
    apply h
    rw [BracketedReal.cutAbs, BracketedReal.posPart_of_nonpos hx,
      BracketedReal.posPart_of_nonneg (neg_nonneg.mpr hx), zero_add, neg_sq]
  exact h (by
    have hx : 0 ≤ x := cut_le_of_not_ge hn
    rw [BracketedReal.cutAbs, BracketedReal.posPart_of_nonneg hx,
      BracketedReal.posPart_of_nonpos (neg_nonpos.mpr hx), add_zero])

/-- Markov's inequality for cut-valued simple functions with a positive lower bound on
the threshold. The reciprocal is taken constructively. -/
theorem cutMarkov_upperTail (μ : CutMeasure X) {P : FiniteMeasurablePartition X n}
    {a : Fin n → CutReal} {f : X → CutReal} (hf : P.Represents a f) (ha : ∀ i, 0 ≤ a i)
    {mask : Fin n → Bool} {c : CutReal} (hc : BracketedReal.HasPositiveLowerBound c)
    (hmask : ∀ i, mask i = true ↔ c ≤ a i) :
    ∃ htail : MeasurableSet {x | c ≤ f x},
      μ.value {x | c ≤ f x} htail ≤ BracketedReal.reciprocalPositive c hc * P.integral μ a := by
  obtain ⟨htail, htailBound⟩ := markov_upperTail μ hf ha hmask
  refine ⟨htail, ?_⟩
  have hn := (BracketedReal.reciprocalPositive_hasPositiveLowerBound hc).nonneg
  have hb := mul_le_mul_of_nonneg_left htailBound hn
  simpa only [← mul_assoc, BracketedReal.reciprocalPositive_signedMul hc, one_mul] using hb

/-- Chebyshev's second-moment bound for cut-valued simple functions. The center can be chosen
to be the expectation, and the Boolean mask supplies the comparisons with the radius. -/
theorem cutChebyshev_upperTail (μ : CutMeasure X) {P : FiniteMeasurablePartition X n}
    {a : Fin n → CutReal} {f : X → CutReal} (hf : P.Represents a f) (center : CutReal)
    {ε : CutReal} (hε : BracketedReal.HasPositiveLowerBound ε)
    {mask : Fin n → Bool}
    (hmask : ∀ i, mask i = true ↔ ε ≤ BracketedReal.cutAbs (a i - center)) :
    ∃ htail : MeasurableSet {x | ε ≤ BracketedReal.cutAbs (f x - center)},
      μ.value {x | ε ≤ BracketedReal.cutAbs (f x - center)} htail ≤
        (BracketedReal.reciprocalPositive ε hε) ^ 2 *
          P.integral μ (fun i => BracketedReal.cutAbs (a i - center) ^ 2) := by
  let d (i : Fin n) := BracketedReal.cutAbs (a i - center)
  have hrep : P.Represents d (fun x => BracketedReal.cutAbs (f x - center)) :=
    fun i x hx => congrArg (fun y => BracketedReal.cutAbs (y - center)) (hf i x hx)
  have hE := selectedEvent_eq_upperTail hrep hmask
  let htail : MeasurableSet {x | ε ≤ BracketedReal.cutAbs (f x - center)} :=
    hE ▸ P.measurableSet_selectedEvent mask
  refine ⟨htail, ?_⟩
  have hn (i : Fin n) : 0 ≤ d i := BracketedReal.cutAbs_nonneg _
  have hsquare (i : Fin n) (hi : mask i = true) : ε ^ 2 ≤ d i ^ 2 := by
    have h := (hmask i).mp hi
    simpa only [pow_two] using (mul_le_mul_of_nonneg_right h hε.nonneg).trans
      (mul_le_mul_of_nonneg_left h (hn i))
  have hb := P.markov_selected μ (fun i => d i ^ 2) mask (ε ^ 2)
    (fun i => pow_nonneg (hn i) _) hsquare
  have hm := μ.value_congr hE (P.measurableSet_selectedEvent mask) htail
  rw [hm] at hb
  let r := BracketedReal.reciprocalPositive ε hε
  have hr : 0 ≤ r := (BracketedReal.reciprocalPositive_hasPositiveLowerBound hε).nonneg
  have hmul : r * ε = 1 := BracketedReal.reciprocalPositive_signedMul hε
  have hmulSq : r ^ 2 * ε ^ 2 = 1 := by rw [← mul_pow, hmul, one_pow]
  simpa only [← mul_assoc, hmulSq, one_mul] using
    (mul_le_mul_of_nonneg_left hb (pow_nonneg hr 2))

end PhiMeans.ChoiceFree.FiniteMeasurablePartition
