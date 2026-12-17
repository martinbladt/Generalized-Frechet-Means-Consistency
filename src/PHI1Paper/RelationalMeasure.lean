module

public import PHI1Paper.Native.ChoiceFreeCutFiniteAtomicIntegral
public import PHI1Paper.Native.ChoiceFreeCutMeasureBudgetedSum
public import PHI1Paper.FiniteIntegralCore

@[expose] public section

/-! # Relational measures and integrals of countable mixtures

Candidate continuation 12. A unique measure is realized event by event as a
cut, rather than extracted as data from an existential proposition. The
budgeted mixture already has a countable-additivity proof. Here we connect
it to actual simple and extended lower integrals.
-/
namespace PhiMeans.ChoiceFree
open Set BracketedReal ExtendedCutIntegral
set_option autoImplicit false
local notation "C" => CutReal
local notation "Q" => ConstructiveRational
local notation "q" => (ofBase : Q → C)
private local instance (priority := 2500) : IsOrderedRing Q :=
  BracketedReal.orderedRingOfStrictLinearOrder
private local instance (priority := 2500) : NoMaxOrder Q :=
  ⟨fun a => ⟨a+1,lt_add_of_pos_right a ConstructiveRational.zero_lt_fraction_one⟩⟩
private local instance (priority := 2500) : AddLeftReflectLE Q where
  le_of_add_le_add_left h := IsOrderedCancelAddMonoid.le_of_add_le_add_left _ _ _ h
private local instance (priority := 2500) : AddRightReflectLE Q where
  le_of_add_le_add_right h := IsOrderedCancelAddMonoid.le_of_add_le_add_right _ _ _ h
private local instance : IsOrderedRing C := FiniteMeasurablePartition.cutOrderedRing
private local instance (priority := 2500) : AddLeftReflectLE C where
  le_of_add_le_add_left {a _ _} h := by
    have H := BracketedReal.add_le_add (le_rfl : -a ≤ -a) h
    simpa only [← _root_.add_assoc, neg_add_cancel, _root_.zero_add] using H
private local instance (priority := 2500) : AddRightReflectLE C where
  le_of_add_le_add_right {a _ _} h := by
    have H := BracketedReal.add_le_add h (le_rfl : -a ≤ -a)
    simpa only [_root_.add_assoc, add_neg_cancel, _root_.add_zero] using H

variable {X : Type*} [MeasurableSpace X]

namespace CutMeasure

private theorem uniqueEventValue_exists (P : CutMeasure X → Prop)
    (h : ∃! μ, P μ) (E : Set X) (hE : MeasurableSet E) :
    ∃! v : C, ∃ μ, P μ ∧ v = μ.value E hE := by
  obtain ⟨μ,hμ,huniq⟩ := h
  refine ⟨μ.value E hE,⟨μ,hμ,rfl⟩,?_⟩
  rintro v ⟨ν,hν,rfl⟩
  rw [huniq ν hν]

private def uniqueEventValue (P : CutMeasure X → Prop) (h : ∃! μ, P μ)
    (E : Set X) (hE : MeasurableSet E) : C :=
  cutOfUniqueValue (fun v => ∃ μ, P μ ∧ v = μ.value E hE)
    (uniqueEventValue_exists P h E hE)

private theorem uniqueEventValue_eq (P : CutMeasure X → Prop) (h : ∃! μ, P μ)
    {μ : CutMeasure X} (hμ : P μ) (E : Set X) (hE : MeasurableSet E) :
    uniqueEventValue P h E hE = μ.value E hE :=
  cutOfUniqueValue_eq _ _ ⟨μ,hμ,rfl⟩

/-- Unique descriptions of cut measures can be realized without extracting
an arbitrary Type-valued witness. Each event value is a unique cut. -/
def ofUnique (P : CutMeasure X → Prop) (h : ∃! μ, P μ) : CutMeasure X where
  value := uniqueEventValue P h
  value_empty := by
    have hex := h
    obtain ⟨μ,hμ,_⟩ := hex
    exact (uniqueEventValue_eq P h hμ _ _).trans μ.value_empty
  nonnegative E hE := by
    have hex := h
    obtain ⟨μ,hμ,_⟩ := hex
    rw [uniqueEventValue_eq P h hμ]
    exact μ.nonnegative E hE
  countablyAdditive E hD hE := by
    have hex := h
    obtain ⟨μ,hμ,_⟩ := hex
    have hValues : (fun n => uniqueEventValue P h (E n) (hE n)) =
        fun n => μ.value (E n) (hE n) :=
      funext (fun n => uniqueEventValue_eq P h hμ _ _)
    rw [hValues]
    exact (uniqueEventValue_eq P h hμ (⋃ n, E n) (MeasurableSpace.measurableSet_iUnion _ E hE)).symm ▸
      μ.countablyAdditive E hD hE

theorem ofUnique_eq (P : CutMeasure X → Prop) (h : ∃! μ, P μ)
    {μ : CutMeasure X} (hμ : P μ) : ofUnique P h = μ :=
  eq_of_event_values _ _ (uniqueEventValue_eq P h hμ)

/-- Finite measure prefixes, keeping the measures in their original order. -/
def seriesPrefix (μ : ℕ → CutMeasure X) : ℕ → CutMeasure X
  | 0 => FiniteOrderedMeasure.zero
  | n+1 => (seriesPrefix μ n).addFinite (μ n)

theorem seriesPrefix_value (μ : ℕ → CutMeasure X) (E : Set X)
    (hE : MeasurableSet E) (n : ℕ) :
    (seriesPrefix μ n).value E hE = partialSum (fun j => (μ j).value E hE) n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    change (seriesPrefix μ n).value E hE+(μ n).value E hE = _
    rw [ih,partialSum]

end CutMeasure

private theorem cutConvergesTo_sumFin12 {n : ℕ} {u : Fin n → ℕ → C}
    {a : Fin n → C} (h : ∀ i, CutConvergesTo (u i) (a i)) :
    CutConvergesTo (fun m => sumFin (fun i => u i m)) (sumFin a) := by
  induction n with
  | zero => exact UniformSimpleApproximation.cutConvergesTo_constant 0
  | succ n ih =>
    exact PhiMeans.ChoiceFree.CutConvergesTo.add (h 0) (ih (fun i : Fin n => h i.succ))

namespace CutSimpleFunction

theorem integral_seriesPrefix (s : CutSimpleFunction X) (μ : ℕ → CutMeasure X)
    (n : ℕ) : s.integral (CutMeasure.seriesPrefix μ n) =
      partialSum (fun j => s.integral (μ j)) n := by
  induction n with
  | zero =>
    change sumFin (fun i : Fin s.count => s.coeff i*0) = 0
    simp only [mul_zero,sumFin_zero]
  | succ n ih =>
    change s.integral ((CutMeasure.seriesPrefix μ n).addFinite (μ n)) = _
    rw [s.integral_addFinite,ih,partialSum]

/-- For every simple observable (including signed ones), integrating the
mixture is the limit of integrals against its finite measure prefixes. -/
theorem integral_budgetedSum_converges (s : CutSimpleFunction X)
    (W : CutPositiveSeries) (μ : ℕ → CutMeasure X)
    (hBound : ∀ i E hE, (μ i).value E hE ≤ W.term i) :
    CutConvergesTo (fun n => s.integral (CutMeasure.seriesPrefix μ n))
      (s.integral (CutMeasure.budgetedSum W μ hBound)) := by
  let S (i : Fin s.count) := CutMeasure.budgetedEventSeries W μ hBound
    (s.partition.cell i) (s.partition.measurable_cell i)
  have hConv := cutConvergesTo_sumFin12 (fun i : Fin s.count =>
    UniformSimpleApproximation.cutConvergesTo_mul_left (s.coeff i) (S i).prefix_converges)
  have hSeq : (fun n => s.integral (CutMeasure.seriesPrefix μ n)) =
      fun n => sumFin (fun i => s.coeff i * partialSum (S i).term n) := by
    funext n
    change sumFin (fun i => s.coeff i*(CutMeasure.seriesPrefix μ n).value
      (s.partition.cell i) (s.partition.measurable_cell i)) = _
    apply sumFin_congr
    intro i
    rw [CutMeasure.seriesPrefix_value]
    rfl
  rw [hSeq]
  exact hConv

/-- Nonnegative simple values have nonnegative integrals, including for
presentations containing empty cells. -/
theorem integral_nonnegative12 (s : CutSimpleFunction X) (μ : CutMeasure X)
    (hs : ∀ x, 0 ≤ s.toFun x) : 0 ≤ s.integral μ := by
  have h := CutSimpleFunction.integral_mono μ (s := CutSimpleFunction.const 0) (t := s) hs
  rwa [CutSimpleFunction.integral_const,zero_mul] at h

theorem integral_seriesPrefix_le_budgetedSum (s : CutSimpleFunction X)
    (W : CutPositiveSeries) (μ : ℕ → CutMeasure X)
    (hBound : ∀ i E hE, (μ i).value E hE ≤ W.term i)
    (hs : ∀ x, 0 ≤ s.toFun x) (n : ℕ) :
    s.integral (CutMeasure.seriesPrefix μ n) ≤
      s.integral (CutMeasure.budgetedSum W μ hBound) := by
  have hMono : Monotone (fun k => s.integral (CutMeasure.seriesPrefix μ k)) := by
    intro i j hij
    change s.integral (CutMeasure.seriesPrefix μ i) ≤ s.integral (CutMeasure.seriesPrefix μ j)
    rw [s.integral_seriesPrefix,s.integral_seriesPrefix]
    exact CutPositiveSeries.partialSum_mono_of_nonnegative
      (fun k => s.integral_nonnegative12 (μ k) hs) hij
  have hConv := s.integral_budgetedSum_converges W μ hBound
  apply le_of_forall_le_add_ofBase
  intro ε hε
  obtain ⟨N,hN⟩ := hConv ε hε
  exact (hMono (le_max_left n N)).trans (hN (max n N) (le_max_right n N)).1

end CutSimpleFunction

namespace ExtendedCutIntegral

/-- The nonnegative lower integral of a countable budgeted mixture is
exactly the union of the lower integrals of its finite measure prefixes.
This does not assume that the integrand has finite integral. -/
theorem lowerIntegral_budgetedSum (W : CutPositiveSeries) (μ : ℕ → CutMeasure X)
    (hBound : ∀ i E hE, (μ i).value E hE ≤ W.term i) (f : X → C) :
    lowerIntegral (CutMeasure.budgetedSum W μ hBound) f =
      ⋃ n, lowerIntegral (CutMeasure.seriesPrefix μ n) f := by
  apply Set.ext
  intro r
  constructor
  · rintro ⟨s,hs,hr⟩
    obtain ⟨b,hrb,hb⟩ := (s.integral (CutMeasure.budgetedSum W μ hBound)).rounded hr
    obtain ⟨N,hN⟩ := s.integral_budgetedSum_converges W μ hBound (b-r) (sub_pos.mpr hrb)
    refine Set.mem_iUnion.mpr ⟨N,s,hs,?_⟩
    have he := add_ofBase_lower.mp ((hN N le_rfl).2 b hb)
    rwa [sub_sub_cancel] at he
  · intro h
    obtain ⟨n,s,hs,hr⟩ := Set.mem_iUnion.mp h
    exact ⟨s,hs,s.integral_seriesPrefix_le_budgetedSum W μ hBound (fun x => (hs x).1) n r hr⟩

/-- Upper bounds for simple integrals against all finite measure prefixes
imply the actual finite-integral hypothesis. -/
theorem hasFiniteValue_budgetedSum_of_prefix (W : CutPositiveSeries)
    (μ : ℕ → CutMeasure X) (hBound : ∀ i E hE, (μ i).value E hE ≤ W.term i)
    {f : X → C} {B : C} (h : ∀ n (s : CutSimpleFunction X), Minorant f s →
      s.integral (CutMeasure.seriesPrefix μ n) ≤ B) :
    HasFiniteValue (CutMeasure.budgetedSum W μ hBound) f := by
  refine ⟨B,fun s hs => ?_⟩
  apply le_of_forall_le_add_ofBase
  intro ε hε
  obtain ⟨N,hN⟩ := s.integral_budgetedSum_converges W μ hBound ε hε
  exact (hN N le_rfl).2.trans (BracketedReal.add_le_add (h N s hs) le_rfl)

end ExtendedCutIntegral
end PhiMeans.ChoiceFree
