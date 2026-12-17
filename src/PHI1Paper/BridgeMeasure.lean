module

public import PHI1Paper.BridgeReal
public import PHI1Paper.FiniteIntegralCore
public import Mathlib.MeasureTheory.Integral.Lebesgue.Basic
public import Mathlib.MeasureTheory.Integral.Lebesgue.Add
public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.MeasureTheory.Measure.Real

@[expose] public section

/-! # Mathlib measures as cut measures, and the cut integral as `lintegral` (classical)

A finite Mathlib measure `μ` on `X` gives a `CutMeasure X` of the core (`cutMeasureOf μ`), with
the value `ofReal (μ.real s)` on every measurable set.  The extended cut integral of a function
`f : X → CutReal` against it is Mathlib's lower Lebesgue integral of `ofReal ∘ toReal ∘ f`:
a cut simple function is a Mathlib simple function with the same integral, and conversely.
-/

namespace PHI1Paper.Bridge

open PhiMeans.ChoiceFree PhiMeans.ChoiceFree.ExtendedCutIntegral MeasureTheory Set
open PhiMeans.ChoiceFree.BracketedReal (ofBase)

variable {X : Type*} [MeasurableSpace X]

theorem partialSum_eq_sum (g : ℕ → ℝ) (n : ℕ) :
    partialSum g n = ∑ i ∈ Finset.range n, g i := by
  induction n with
  | zero => rfl
  | succ n ih => rw [Finset.sum_range_succ, ← ih]; rfl

theorem ofReal_partialSum (g : ℕ → ℝ) (n : ℕ) :
    partialSum (fun i => ofReal (g i)) n = ofReal (partialSum g n) := by
  induction n with
  | zero => exact ofReal_zero.symm
  | succ n ih =>
    show partialSum (fun i => ofReal (g i)) n + ofReal (g n) = ofReal (partialSum g n + g n)
    rw [ofReal_add, ih]

theorem isLUB_partialSum_measureReal (μ : Measure X) [IsFiniteMeasure μ] {f : ℕ → Set X}
    (hf : ∀ n, MeasurableSet (f n)) (hd : Pairwise (Function.onFun Disjoint f)) :
    IsLUB (range (partialSum fun n => μ.real (f n))) (μ.real (⋃ n, f n)) := by
  have hmono : Monotone (partialSum fun n => μ.real (f n)) := by
    apply monotone_nat_of_le_succ
    intro n
    show partialSum _ n ≤ partialSum _ n + μ.real (f n)
    exact le_add_of_nonneg_right measureReal_nonneg
  have hsum : HasSum (fun n => μ.real (f n)) (μ.real (⋃ n, f n)) := by
    have h1 : μ (⋃ n, f n) = ∑' n, μ (f n) := measure_iUnion hd hf
    have h2 : (∑' n, μ (f n)) ≠ ⊤ := by rw [← h1]; exact measure_ne_top _ _
    have h3 := ENNReal.hasSum_toReal (f := fun n => μ (f n)) h2
    have h4 : (μ (⋃ n, f n)).toReal = ∑' n, (μ (f n)).toReal := by
      rw [h1, ENNReal.tsum_toReal_eq (fun n => measure_ne_top _ _)]
    show HasSum (fun n => (μ (f n)).toReal) (μ (⋃ n, f n)).toReal
    rw [h4]; exact h3
  have ht := hsum.tendsto_sum_nat
  have hfun : (partialSum fun n => μ.real (f n)) = fun n => ∑ i ∈ Finset.range n, μ.real (f i) :=
    funext (partialSum_eq_sum _)
  rw [hfun] at hmono ⊢
  exact isLUB_of_tendsto_atTop hmono ht

/-- A finite Mathlib measure as a cut measure of the core. -/
noncomputable def cutMeasureOf (μ : Measure X) [IsFiniteMeasure μ] : CutMeasure X where
  value s _ := ofReal (μ.real s)
  value_empty := by simp [ofReal_zero]
  nonnegative s _ := ofReal_nonneg measureReal_nonneg
  countablyAdditive f hdisj hf := by
    have hd : Pairwise (Function.onFun Disjoint f) := fun i j hij =>
      Set.disjoint_left.mpr fun x hi hj => hdisj hij x hi hj
    have key := isLUB_partialSum_measureReal μ hf hd
    let e : ℝ ≃o CutReal := realCutEquiv.toOrderIso
    have h2 := e.isLUB_image'.mpr key
    have himg : e '' range (partialSum fun n => μ.real (f n)) =
        range (partialSum fun n => ofReal (μ.real (f n))) := by
      ext v
      simp only [mem_image, mem_range]
      constructor
      · rintro ⟨_, ⟨n, rfl⟩, rfl⟩
        exact ⟨n, ofReal_partialSum _ n⟩
      · rintro ⟨n, rfl⟩
        exact ⟨_, ⟨n, rfl⟩, (ofReal_partialSum _ n).symm⟩
    rw [himg] at h2
    exact h2

theorem cutMeasureOf_value (μ : Measure X) [IsFiniteMeasure μ] (s : Set X) (hs : MeasurableSet s) :
    (cutMeasureOf μ).value s hs = ofReal (μ.real s) := rfl

theorem cutMeasureOf_total (μ : Measure X) [IsProbabilityMeasure μ] :
    (cutMeasureOf μ).total = 1 := by
  change ofReal (μ.real univ) = 1
  rw [probReal_univ, ofReal_one]


section simple

variable (μ : Measure X) [IsFiniteMeasure μ]

theorem toReal_sumFin {n : ℕ} (f : Fin n → CutReal) :
    toReal (sumFin f) = ∑ i, toReal (f i) := by
  induction n with
  | zero => simp [sumFin, toReal_zero]
  | succ n ih => rw [sumFin, toReal_add, ih, Fin.sum_univ_succ]

theorem toReal_integral (s : CutSimpleFunction X) :
    toReal (s.integral (cutMeasureOf μ)) =
      ∑ i : Fin s.count, toReal (s.coeff i) * μ.real (s.partition.cell i) := by
  unfold CutSimpleFunction.integral FiniteMeasurablePartition.integral
  rw [toReal_sumFin]
  refine Finset.sum_congr rfl fun i _ => ?_
  change toReal (s.coeff i * ofReal (μ.real (s.partition.cell i))) = _
  rw [toReal_mul, toReal_ofReal]

/-- The Mathlib simple function of a cut simple function. -/
noncomputable def toSimpleFunc (s : CutSimpleFunction X) : SimpleFunc X ENNReal where
  toFun x := ENNReal.ofReal (toReal (s.toFun x))
  measurableSet_fiber' a := by
    have : (fun x => ENNReal.ofReal (toReal (s.toFun x))) ⁻¹' {a} =
        ⋃ i ∈ (Finset.univ.filter fun i : Fin s.count => ENNReal.ofReal (toReal (s.coeff i)) = a),
          s.partition.cell i := by
      ext x
      simp only [mem_preimage, mem_singleton_iff, mem_iUnion, Finset.mem_filter,
        Finset.mem_univ, true_and, exists_prop]
      constructor
      · intro hx
        obtain ⟨i, hi⟩ := s.partition.covers x
        refine ⟨i, ?_, hi⟩
        rw [← s.represents i x hi]; exact hx
      · rintro ⟨i, hi, hxi⟩
        rw [s.represents i x hxi]; exact hi
    rw [this]
    exact Finset.measurableSet_biUnion _ fun i _ => s.partition.measurable_cell i
  finite_range' := by
    refine (Set.finite_range
      (fun i : Fin s.count => ENNReal.ofReal (toReal (s.coeff i)))).subset ?_
    rintro _ ⟨x, rfl⟩
    obtain ⟨i, hi⟩ := s.partition.covers x
    exact ⟨i, by simp [s.represents i x hi]⟩

@[simp] theorem toSimpleFunc_apply (s : CutSimpleFunction X) (x : X) :
    toSimpleFunc s x = ENNReal.ofReal (toReal (s.toFun x)) := rfl

theorem toSimpleFunc_lintegral (s : CutSimpleFunction X) :
    (toSimpleFunc s).lintegral μ =
      ∑ i : Fin s.count, ENNReal.ofReal (toReal (s.coeff i)) * μ (s.partition.cell i) := by
  rw [← SimpleFunc.lintegral_eq_lintegral]
  have hpt : ∀ x, toSimpleFunc s x = ∑ i : Fin s.count,
      (s.partition.cell i).indicator (fun _ => ENNReal.ofReal (toReal (s.coeff i))) x := by
    intro x
    obtain ⟨i0, hi0⟩ := s.partition.covers x
    rw [Finset.sum_eq_single i0]
    · simp [indicator, hi0, s.represents i0 x hi0]
    · intro j _ hj
      have : x ∉ s.partition.cell j := fun hxj => s.partition.disjoint_cells hj x hxj hi0
      simp [Set.indicator_of_notMem this]
    · intro h; exact absurd (Finset.mem_univ _) h
  simp_rw [hpt]
  rw [lintegral_finsetSum _ (fun i _ => measurable_const.indicator (s.partition.measurable_cell i))]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [lintegral_indicator_const (s.partition.measurable_cell i)]

theorem toSimpleFunc_le {f : X → CutReal} {s : CutSimpleFunction X} (h : Minorant f s) (x : X) :
    toSimpleFunc s x ≤ ENNReal.ofReal (toReal (f x)) :=
  ENNReal.ofReal_le_ofReal (toReal_le.mpr (h x).2)

theorem coeff_nonneg_of_mem {f : X → CutReal} {s : CutSimpleFunction X} (h : Minorant f s)
    {i : Fin s.count} {x : X} (hx : x ∈ s.partition.cell i) : 0 ≤ toReal (s.coeff i) := by
  have := (h x).1
  rw [← s.represents i x hx, ← toReal_zero]
  exact toReal_le.mpr this

theorem ofReal_integral_eq {f : X → CutReal} {s : CutSimpleFunction X} (h : Minorant f s) :
    ENNReal.ofReal (toReal (s.integral (cutMeasureOf μ))) = (toSimpleFunc s).lintegral μ := by
  have hterm : ∀ i : Fin s.count, 0 ≤ toReal (s.coeff i) * μ.real (s.partition.cell i) := by
    intro i
    rcases (s.partition.cell i).eq_empty_or_nonempty with he | ⟨x, hx⟩
    · simp [he]
    · exact mul_nonneg (coeff_nonneg_of_mem h hx) measureReal_nonneg
  rw [toReal_integral, toSimpleFunc_lintegral, ENNReal.ofReal_sum_of_nonneg (fun i _ => hterm i)]
  refine Finset.sum_congr rfl fun i _ => ?_
  rcases (s.partition.cell i).eq_empty_or_nonempty with he | ⟨x, hx⟩
  · simp [he]
  · rw [ENNReal.ofReal_mul (coeff_nonneg_of_mem h hx), Measure.real,
      ENNReal.ofReal_toReal (measure_ne_top _ _)]

/-- The cut simple function of a Mathlib simple function. -/
noncomputable def ofSimpleFunc (g : SimpleFunc X ENNReal) : CutSimpleFunction X where
  count := g.range.card
  partition :=
    { cell := fun i => g ⁻¹' {((g.range.equivFin.symm i : g.range) : ENNReal)}
      measurable_cell := fun i => g.measurableSet_fiber _
      disjoint_cells := by
        intro i j hij x hxi hxj
        have h1 : g x = ((g.range.equivFin.symm i : g.range) : ENNReal) := hxi
        have h2 : g x = ((g.range.equivFin.symm j : g.range) : ENNReal) := hxj
        exact hij (g.range.equivFin.symm.injective (Subtype.ext (h1.symm.trans h2)))
      covers := fun x => ⟨g.range.equivFin ⟨g x, g.mem_range_self x⟩, by simp⟩ }
  coeff := fun i => ofReal (((g.range.equivFin.symm i : g.range) : ENNReal).toReal)
  toFun := fun x => ofReal ((g x).toReal)
  represents := by
    intro i x hx
    have h1 : g x = ((g.range.equivFin.symm i : g.range) : ENNReal) := hx
    simp [h1]
  stable_cell := fun _ _ h => not_not.mp h

theorem ofSimpleFunc_toFun (g : SimpleFunc X ENNReal) (x : X) :
    (ofSimpleFunc g).toFun x = ofReal ((g x).toReal) := rfl

theorem ofSimpleFunc_minorant {f : X → CutReal} (hf : ∀ x, 0 ≤ f x) {g : SimpleFunc X ENNReal}
    (hg : ∀ x, g x ≤ ENNReal.ofReal (toReal (f x))) : Minorant f (ofSimpleFunc g) := by
  intro x
  refine ⟨ofReal_nonneg ENNReal.toReal_nonneg, ?_⟩
  rw [ofSimpleFunc_toFun]
  conv_rhs => rw [← ofReal_toReal (f x)]
  refine ofReal_le.mpr (ENNReal.toReal_le_of_le_ofReal ?_ (hg x))
  rw [← toReal_zero]; exact toReal_le.mpr (hf x)

theorem toReal_ofSimpleFunc_integral (g : SimpleFunc X ENNReal) (hfin : ∀ x, g x ≠ ⊤) :
    toReal ((ofSimpleFunc g).integral (cutMeasureOf μ)) = (g.lintegral μ).toReal := by
  rw [toReal_integral]
  have hne : ∀ a ∈ g.range, a ≠ ⊤ := by
    intro a ha
    obtain ⟨x, rfl⟩ := SimpleFunc.mem_range.mp ha
    exact hfin x
  unfold SimpleFunc.lintegral
  rw [ENNReal.toReal_sum (fun a ha => ENNReal.mul_ne_top (hne a ha) (measure_ne_top _ _))]
  have e : ∀ i : Fin (ofSimpleFunc g).count,
      toReal ((ofSimpleFunc g).coeff i) * μ.real ((ofSimpleFunc g).partition.cell i) =
      (fun a : g.range => (a : ENNReal).toReal * μ.real (g ⁻¹' {(a : ENNReal)}))
        (g.range.equivFin.symm i) := by
    intro i
    change toReal (ofReal _) * _ = _
    rw [toReal_ofReal]
    rfl
  calc ∑ i : Fin (ofSimpleFunc g).count, _
      = ∑ i : Fin g.range.card,
          (fun a : g.range => (a : ENNReal).toReal * μ.real (g ⁻¹' {(a : ENNReal)}))
            (g.range.equivFin.symm i) := Finset.sum_congr rfl fun i _ => e i
    _ = ∑ a : g.range, (a : ENNReal).toReal * μ.real (g ⁻¹' {(a : ENNReal)}) :=
        Equiv.sum_comp g.range.equivFin.symm
          (fun a : g.range => (a : ENNReal).toReal * μ.real (g ⁻¹' {(a : ENNReal)}))
    _ = ∑ a ∈ g.range, a.toReal * μ.real (g ⁻¹' {a}) :=
        Finset.sum_coe_sort g.range (fun a => a.toReal * μ.real (g ⁻¹' {a}))
    _ = ∑ a ∈ g.range, (a * μ (g ⁻¹' {a})).toReal := by
        refine Finset.sum_congr rfl fun a _ => ?_
        rw [ENNReal.toReal_mul]; rfl

theorem simple_lintegral_ne_top (g : SimpleFunc X ENNReal) (hfin : ∀ x, g x ≠ ⊤) :
    g.lintegral μ ≠ ⊤ := by
  unfold SimpleFunc.lintegral
  refine ENNReal.sum_ne_top.mpr fun a ha => ?_
  obtain ⟨x, rfl⟩ := SimpleFunc.mem_range.mp ha
  exact ENNReal.mul_ne_top (hfin x) (measure_ne_top _ _)

end simple


section integral

variable (μ : Measure X) [IsFiniteMeasure μ]

theorem lintegral_le_of_bound {f : X → CutReal} (hf : ∀ x, 0 ≤ f x) {b : ℝ} (hb : 0 ≤ b)
    (H : ∀ s : CutSimpleFunction X, Minorant f s → toReal (s.integral (cutMeasureOf μ)) ≤ b) :
    ∫⁻ x, ENNReal.ofReal (toReal (f x)) ∂μ ≤ ENNReal.ofReal b := by
  rw [lintegral_def]
  refine iSup₂_le fun g hg => ?_
  have hfin : ∀ x, g x ≠ ⊤ := fun x => ne_top_of_le_ne_top ENNReal.ofReal_ne_top (hg x)
  have hmin := ofSimpleFunc_minorant hf (g := g) hg
  have := H _ hmin
  rw [toReal_ofSimpleFunc_integral μ g hfin] at this
  exact (ENNReal.le_ofReal_iff_toReal_le (simple_lintegral_ne_top μ g hfin) hb).mpr this

theorem ofReal_integral_le_lintegral {f : X → CutReal} {s : CutSimpleFunction X}
    (h : Minorant f s) :
    ENNReal.ofReal (toReal (s.integral (cutMeasureOf μ))) ≤
      ∫⁻ x, ENNReal.ofReal (toReal (f x)) ∂μ := by
  rw [ofReal_integral_eq μ h, ← SimpleFunc.lintegral_eq_lintegral]
  exact lintegral_mono (toSimpleFunc_le h)

/-- Finiteness of the extended cut integral is finiteness of the lower Lebesgue integral. -/
theorem hasFiniteValue_iff {f : X → CutReal} (hf : ∀ x, 0 ≤ f x) :
    HasFiniteValue (cutMeasureOf μ) f ↔
      ∫⁻ x, ENNReal.ofReal (toReal (f x)) ∂μ ≠ ⊤ := by
  constructor
  · rintro ⟨B, hB⟩
    have := lintegral_le_of_bound μ hf (le_max_right (toReal B) 0)
      (fun s hs => (toReal_le.mpr (hB s hs)).trans (le_max_left _ _))
    exact ne_top_of_le_ne_top ENNReal.ofReal_ne_top this
  · intro hL
    refine ⟨ofReal (∫⁻ x, ENNReal.ofReal (toReal (f x)) ∂μ).toReal, fun s hs => ?_⟩
    apply toReal_le.mp
    rw [toReal_ofReal]
    exact (ENNReal.ofReal_le_iff_le_toReal hL).mp (ofReal_integral_le_lintegral μ hs)

/-- The finite value of the extended cut integral is the real Lebesgue integral. -/
theorem toReal_finiteValue (em : ∀ P : Prop, P ∨ ¬ P) {f : X → CutReal} (hf : ∀ x, 0 ≤ f x)
    (h : HasFiniteValue (cutMeasureOf μ) f) :
    toReal (finiteValue em (cutMeasureOf μ) f hf h) =
      (∫⁻ x, ENNReal.ofReal (toReal (f x)) ∂μ).toReal := by
  obtain ⟨hub, hleast⟩ := finiteValue_spec em (cutMeasureOf μ) hf h
  have hL := (hasFiniteValue_iff μ hf).mp h
  apply le_antisymm
  · have h1 : finiteValue em (cutMeasureOf μ) f hf h ≤
        ofReal (∫⁻ x, ENNReal.ofReal (toReal (f x)) ∂μ).toReal := by
      refine hleast _ (fun s hs => ?_)
      apply toReal_le.mp
      rw [toReal_ofReal]
      exact (ENNReal.ofReal_le_iff_le_toReal hL).mp (ofReal_integral_le_lintegral μ hs)
    have := toReal_le.mpr h1
    rwa [toReal_ofReal] at this
  · have h0 : 0 ≤ toReal (finiteValue em (cutMeasureOf μ) f hf h) := by
      have h2 := hub (CutSimpleFunction.const 0) (fun x => ⟨le_rfl, hf x⟩)
      have h3 : toReal ((CutSimpleFunction.const (X := X) 0).integral (cutMeasureOf μ)) = 0 := by
        rw [toReal_integral]
        simp [CutSimpleFunction.const, toReal_zero]
      rw [← h3]
      exact toReal_le.mpr h2
    have := lintegral_le_of_bound μ hf h0 (fun s hs => toReal_le.mpr (hub s hs))
    exact ENNReal.toReal_le_of_le_ofReal h0 this

end integral

end PHI1Paper.Bridge
