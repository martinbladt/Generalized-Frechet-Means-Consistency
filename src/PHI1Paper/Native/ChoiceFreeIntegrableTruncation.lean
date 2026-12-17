module

public import PHI1ACFree.Native.ChoiceFreeIntegrableOperations
public import PHI1Paper.Native.ChoiceFreeL1Markov
public import PHI1ACFree.Native.ChoiceFreeMeasureLimits
@[expose] public section

/-! # Summability of integer truncation tails for integrable samples

Above an upper bound for a fixed simple approximation, a finite block of integer
threshold indicators is bounded pointwise by the absolute approximation error.
This gives the Cauchy criterion for the tail probabilities directly.
-/

namespace PhiMeans.ChoiceFree

open Set BracketedReal

variable {X : Type*} [MeasurableSpace X]

private local instance (priority := 2000) : IsOrderedRing ConstructiveRational :=
  BracketedReal.orderedRingOfStrictLinearOrder

private local instance : IsOrderedRing CutReal := FiniteMeasurablePartition.cutOrderedRing

namespace SimpleL1Representation

open CutSimpleFunction UniformSimpleApproximation

variable {μ : CutMeasure X} {f : X → CutReal}

private theorem lim_le_of_eventual (A : SimpleL1Representation μ f) {c : CutReal}
    (h : ∃ N : ℕ, ∀ n ≥ N, (A.approximation.step n).integral μ ≤ c) : A.integral ≤ c := by
  have hc : A.integral ≤ c + 0 := by
    apply limit_le_add_of_eventual A.approximation.integral_converges (cutConvergesTo_constant c)
    intro ε hε
    obtain ⟨N, hN⟩ := h
    refine ⟨N, fun n hn => (hN n hn).trans ?_⟩
    have he : 0 ≤ (ofBase ε : CutReal) := ofBase_le_iff.mpr hε.le
    have hp : c + 0 ≤ c + ofBase ε := BracketedReal.add_le_add (BracketedReal.le_refl c) he
    simpa only [_root_.add_zero] using hp
  rwa [_root_.add_zero] at hc

/-- Testing by a simple pointwise lower bound is valid when the approximating steps are
nonnegative. A bounded indicator controls the error on each exceptional event. -/
theorem simple_integral_le (A : SimpleL1Representation μ f)
    (hnonneg : ∀ n x, 0 ≤ (A.approximation.step n).toFun x)
    (s : CutSimpleFunction X) (h : ∀ x, s.toFun x ≤ f x) : s.integral μ ≤ A.integral := by
  obtain ⟨C, hC, hBound⟩ := exists_rational_upper_bound s
  have hc : 0 ≤ (ofBase C : CutReal) := ofBase_le_iff.mpr hC.le
  have hlim : s.integral μ ≤ A.integral + 0 := by
    apply limit_le_add_of_eventual (cutConvergesTo_constant (s.integral μ)) A.approximation.integral_converges
    intro ε hε
    obtain ⟨δ, hδ, hδε⟩ := exists_rational_half hε
    obtain ⟨ρ, hρ, hρt⟩ := exists_twice_mul_total_tolerance μ hδ
    obtain ⟨η, hη, hηC⟩ := exists_scalar_mul_tolerance (ofBase C) hδ
    have hρ' : 0 ≤ (ofBase ρ : CutReal) := ofBase_le_iff.mpr hρ.le
    have hρt' : ofBase ρ * μ.total ≤ ofBase δ := by
      apply BracketedReal.le_trans _ hρt
      apply mul_le_mul_of_nonneg_right _ (μ.nonnegative univ measurableSet_univ)
      apply ofBase_le_iff.mpr
      exact le_add_of_nonneg_right hρ.le
    obtain ⟨N, hN⟩ := A.approaches ρ hρ η hη
    refine ⟨N, fun n hn => ?_⟩
    obtain ⟨E, hE, ⟨dE⟩, hηE, hρE⟩ := hN n hn
    let t := A.approximation.step n
    let I := indicator E hE dE (ofBase C)
    have hp : s.integral μ ≤ ((t.add (const (ofBase ρ))).add I).integral μ := by
      apply CutSimpleFunction.integral_mono μ
      intro x
      change s.toFun x ≤ t.toFun x + ofBase ρ + I.toFun x
      cases dE x with
      | isTrue hx =>
        have hI : I.toFun x = ofBase C := indicator_apply_mem _ _ _ _ hx
        rw [hI]
        apply (hBound x).trans
        have hz : (0 : CutReal) + ofBase C ≤ t.toFun x + ofBase ρ + ofBase C :=
          BracketedReal.add_le_add (BracketedReal.add_nonneg (hnonneg n x) hρ')
            (BracketedReal.le_refl (ofBase C))
        rwa [_root_.zero_add] at hz
      | isFalse hx =>
        have hI : I.toFun x = 0 := indicator_apply_not_mem _ _ _ _ hx
        rw [hI, _root_.add_zero]
        exact (h x).trans ((cutDistanceData_dist_le_iff hρ').mp (hρE x hx)).2
    rw [CutSimpleFunction.integral_add, CutSimpleFunction.integral_add, CutSimpleFunction.integral_const] at hp
    have hI : I.integral μ = ofBase C * μ.value E hE := integral_indicator μ E hE dE (ofBase C)
    rw [hI] at hp
    have hMass : ofBase C * μ.value E hE ≤ ofBase δ := calc
      _ ≤ ofBase C * ofBase η := mul_le_mul_of_nonneg_left hηE hc
      _ ≤ cutAbs (ofBase C) * ofBase η :=
        mul_le_mul_of_nonneg_right (le_cutAbs _) (ofBase_le_iff.mpr hη.le)
      _ ≤ _ := hηC
    calc
      _ ≤ t.integral μ + ofBase ρ * μ.total + ofBase C * μ.value E hE := hp
      _ ≤ t.integral μ + ofBase δ + ofBase δ := BracketedReal.add_le_add
        (BracketedReal.add_le_add (BracketedReal.le_refl _) hρt') hMass
      _ = _ := by
        change t.integral μ + ofBase δ + ofBase δ = t.integral μ + 0 + ofBase ε
        rw [_root_.add_zero, _root_.add_assoc, ← ofBase_add, hδε]
  rwa [_root_.add_zero] at hlim

/-- The absolute error of a finite simple approximation to a represented integrable function. -/
def absoluteResidual (A : SimpleL1Representation μ f) (s : CutSimpleFunction X) :
    SimpleL1Representation μ (fun x => cutAbs (f x + (-1) * s.toFun x)) :=
  (A.add (SimpleL1Representation.smul (-1) ((ofSimple s).toSimpleL1Representation μ))).absolute

theorem absoluteResidual_step_nonneg (A : SimpleL1Representation μ f) (s : CutSimpleFunction X)
    (n : ℕ) (x : X) : 0 ≤ ((A.absoluteResidual s).approximation.step n).toFun x := cutAbs_nonneg _

/-- A supplied Cauchy cutoff certifies the absolute residual of that
simple step. -/
theorem step_absoluteResidual_le_of_cauchy_cutoff (A : SimpleL1Representation μ f)
    {ε : ConstructiveRational} (N : ℕ)
    (hN : ∀ m ≥ N, ∀ n ≥ N,
      CutSimpleFunction.l1Distance μ (A.approximation.step m) (A.approximation.step n) ≤ ofBase ε) :
    (A.absoluteResidual (A.approximation.step N)).integral ≤ ofBase ε :=
  lim_le_of_eventual _ ⟨N, fun n hn => hN n hn N le_rfl⟩

/-- A fixed sufficiently late simple step has arbitrarily small integral of its absolute error. -/
theorem exists_step_absoluteResidual_le (A : SimpleL1Representation μ f)
    {ε : ConstructiveRational} (hε : 0 < ε) :
    ∃ m : ℕ, (A.absoluteResidual (A.approximation.step m)).integral ≤ ofBase ε := by
  obtain ⟨N, hN⟩ := A.approximation.cauchy ε hε
  exact ⟨N, A.step_absoluteResidual_le_of_cauchy_cutoff N hN⟩

end SimpleL1Representation

private theorem ofBase_natCast (n : ℕ) : (ofBase (n : ConstructiveRational) : CutReal) = n := by
  induction n with
  | zero => rfl
  | succ n ih => rw [Nat.cast_succ, Nat.cast_succ, ofBase_add, ih]; rfl

private theorem nat_le_cut_of_nat_le {m n : ℕ} (h : m ≤ n) : (m : CutReal) ≤ n := by
  have hp : 0 ≤ (1 : CutReal) := ofBase_le_iff.mpr (by decide : (0 : ConstructiveRational) ≤ 1)
  induction h with
  | refl => exact BracketedReal.le_refl _
  | @step n _ ih =>
    apply ih.trans
    rw [Nat.cast_succ]
    simpa only [_root_.add_zero] using BracketedReal.add_le_add (BracketedReal.le_refl (n : CutReal)) hp

private theorem simple_exists_nat_upper_bound (s : CutSimpleFunction X) :
    ∃ N : ℕ, ∀ x, s.toFun x ≤ N := by
  obtain ⟨C, _, hC⟩ := s.exists_rational_upper_bound
  have h1 : (0 : ConstructiveRational) < 1 := by decide
  obtain ⟨N, hN⟩ := Archimedean.arch C h1
  rw [nsmul_eq_mul, mul_one] at hN
  refine ⟨N, fun x => (hC x).trans ?_⟩
  rw [← ofBase_natCast]
  exact ofBase_le_iff.mpr hN

namespace CutSimpleFunction

variable (E : ℕ → Set X) (hE : ∀ k, MeasurableSet (E k))
    (dE : ∀ k x, Decidable (x ∈ E k))

/-- The sum of the first n indicator functions in an explicitly presented event sequence. -/
def partialIndicators : ℕ → CutSimpleFunction X
  | 0 => const 0
  | n + 1 => add (partialIndicators n) (indicator (E n) (hE n) (dE n) 1)

theorem integral_partialIndicators (μ : CutMeasure X) (n : ℕ) :
    (partialIndicators E hE dE n).integral μ = partialSum (fun k => μ.value (E k) (hE k)) n := by
  induction n with
  | zero => rw [partialIndicators, CutSimpleFunction.integral_const, zero_mul, partialSum]
  | succ n ih =>
    rw [partialIndicators, CutSimpleFunction.integral_add, integral_indicator, one_mul, ih, partialSum]

private theorem partialIndicators_le_nat (n : ℕ) (x : X) :
    (partialIndicators E hE dE n).toFun x ≤ (n : CutReal) := by
  induction n with
  | zero => exact BracketedReal.le_refl (0 : CutReal)
  | succ n ih =>
    change (partialIndicators E hE dE n).toFun x + (indicator (E n) (hE n) (dE n) 1).toFun x ≤
      ((n + 1 : ℕ) : CutReal)
    rw [Nat.cast_succ]
    apply BracketedReal.add_le_add ih
    cases dE n x with
    | isTrue hx => rw [indicator_apply_mem _ _ _ _ hx]
    | isFalse hx =>
      rw [indicator_apply_not_mem _ _ _ _ hx]
      exact ofBase_le_iff.mpr (by decide : (0 : ConstructiveRational) ≤ 1)

/-- Above a cutoff `N`, the count of integer exceedances is bounded by the absolute residual
of any value below the cutoff. The events need only imply the corresponding threshold. -/
theorem partialIndicators_le_absoluteResidual (N n : ℕ) (x : X) {u v : CutReal}
    (hv : v ≤ (N : CutReal)) (hTail : ∀ k, x ∈ E k → ((N + k + 1 : ℕ) : CutReal) ≤ u) :
    (partialIndicators E hE dE n).toFun x ≤ cutAbs (u + (-1) * v) := by
  induction n with
  | zero => exact cutAbs_nonneg _
  | succ n ih =>
    change (partialIndicators E hE dE n).toFun x + (indicator (E n) (hE n) (dE n) 1).toFun x ≤ _
    cases dE n x with
    | isFalse hx => rwa [indicator_apply_not_mem _ _ _ _ hx, _root_.add_zero]
    | isTrue hx =>
      rw [indicator_apply_mem _ _ _ _ hx]
      have hp : ((n + 1 : ℕ) : CutReal) + v ≤ u := calc
        _ ≤ ((n + 1 : ℕ) : CutReal) + (N : CutReal) := BracketedReal.add_le_add (BracketedReal.le_refl _) hv
        _ = ((N + n + 1 : ℕ) : CutReal) := by rw [← Nat.cast_add, show n + 1 + N = N + n + 1 by omega]
        _ ≤ _ := hTail n hx
      have hp' : ((n + 1 : ℕ) : CutReal) ≤ u + (-1) * v := by
        have hs := BracketedReal.add_le_add hp (BracketedReal.le_refl (-v))
        have he : u + (-1) * v = u + -v := by ring
        rw [he]
        simpa only [_root_.add_assoc, add_neg_cancel, _root_.add_zero] using hs
      calc
        _ ≤ ((n + 1 : ℕ) : CutReal) := by
          rw [Nat.cast_succ]
          exact BracketedReal.add_le_add (partialIndicators_le_nat E hE dE n x) (BracketedReal.le_refl _)
        _ ≤ u + (-1) * v := hp'
        _ ≤ _ := le_cutAbs _

end CutSimpleFunction

namespace SimpleL1Representation

variable {μ : CutMeasure X} {f : X → CutReal}

/-- The integer exceedance probabilities of an integrable function have uniformly small block
sums far enough in the tail. This is the Cauchy tail condition for first Borel–Cantelli. -/
theorem integerTail_small (A : SimpleL1Representation μ f)
    (E : ℕ → Set X) (hE : ∀ k, MeasurableSet (E k)) (dE : ∀ k x, Decidable (x ∈ E k))
    (hTail : ∀ k x, x ∈ E k → ((k + 1 : ℕ) : CutReal) ≤ cutAbs (f x)) :
    ∀ ε : ConstructiveRational, 0 < ε → ∃ N : ℕ, ∀ n : ℕ,
      partialSum (fun k => μ.value (E (N + k)) (hE (N + k))) n ≤ ofBase ε := by
  intro ε hε
  obtain ⟨m, hm⟩ := A.absolute.exists_step_absoluteResidual_le hε
  let s := A.absolute.approximation.step m
  let R := A.absolute.absoluteResidual s
  obtain ⟨N, hN⟩ := simple_exists_nat_upper_bound s
  refine ⟨N, fun n => ?_⟩
  let t := CutSimpleFunction.partialIndicators (fun k => E (N + k))
    (fun k => hE (N + k)) (fun k => dE (N + k)) n
  have ht : t.integral μ ≤ R.integral := by
    apply R.simple_integral_le (A.absolute.absoluteResidual_step_nonneg s)
    intro x
    exact CutSimpleFunction.partialIndicators_le_absoluteResidual _ _ _ N n x (hN x)
      (fun k hx => hTail (N + k) x hx)
  rw [← CutSimpleFunction.integral_partialIndicators μ (E := fun k => E (N + k))
    (hE := fun k => hE (N + k)) (dE := fun k => dE (N + k)) n]
  exact ht.trans hm

end SimpleL1Representation

/-- The non-strict integer tail event at index n, with threshold n + 1. -/
def integerTruncationEvent (f : X → CutReal) (n : ℕ) : Set X :=
  {x | ((n + 1 : ℕ) : CutReal) ≤ cutAbs (f x)}

section Marginals

variable {Ω : Type*} [MeasurableSpace Ω]

/-- Identically distributed samples inherit the Cauchy tail bound under diagonal integer
truncation. Independence is unnecessary for this estimate. -/
theorem diagonal_integerTruncation_small {μ : CutMeasure X} {ν : CutMeasure Ω} {f : X → CutReal}
    (A : SimpleL1Representation μ f) (T : ℕ → Ω → X) (hT : ∀ k, Measurable (T k))
    (hMap : ∀ k, ν.map (T k) (hT k) = μ)
    (hE : ∀ k, MeasurableSet (integerTruncationEvent f k))
    (dE : ∀ k x, Decidable (x ∈ integerTruncationEvent f k)) :
    ∀ ε : ConstructiveRational, 0 < ε → ∃ N : ℕ, ∀ n : ℕ,
      partialSum (fun k => ν.value ((T (N + k)) ⁻¹' integerTruncationEvent f (N + k))
        (hT (N + k) (hE (N + k)))) n ≤ ofBase ε := by
  intro ε hε
  obtain ⟨N, hN⟩ := A.integerTail_small (integerTruncationEvent f) hE dE (fun _ _ h => h) ε hε
  refine ⟨N, fun n => ?_⟩
  have he (k : ℕ) : ν.value ((T k) ⁻¹' integerTruncationEvent f k) (hT k (hE k)) =
      μ.value (integerTruncationEvent f k) (hE k) :=
    congrArg (fun m : CutMeasure X => m.value (integerTruncationEvent f k) (hE k)) (hMap k)
  rw [show (fun k => ν.value ((T (N + k)) ⁻¹' integerTruncationEvent f (N + k))
      (hT (N + k) (hE (N + k)))) = (fun k => μ.value (integerTruncationEvent f (N + k)) (hE (N + k)))
      from funext (fun k => he (N + k))]
  exact hN n

/-- Under equal marginal distributions, diagonal integer truncation changes at most finitely
many samples outside a null event. Only the first Borel–Cantelli lemma is needed. -/
theorem diagonal_integerTruncation_infinitelyOften_null {μ : CutMeasure X} {ν : CutMeasure Ω}
    {f : X → CutReal} (A : SimpleL1Representation μ f) (T : ℕ → Ω → X)
    (hT : ∀ k, Measurable (T k)) (hMap : ∀ k, ν.map (T k) (hT k) = μ)
    (hE : ∀ k, MeasurableSet (integerTruncationEvent f k))
    (dE : ∀ k x, Decidable (x ∈ integerTruncationEvent f k))
    (d : ∀ E : Set Ω, MeasurableSet E → ∀ ω, Decidable (ω ∈ E)) :
    ν.value (infinitelyOftenEvent (fun k => (T k) ⁻¹' integerTruncationEvent f k))
      (measurableSet_infinitelyOftenEvent (fun k => hT k (hE k)) d) = 0 := by
  apply first_borelCantelli ν _ (fun k => hT k (hE k)) d
  exact diagonal_integerTruncation_small A T hT hMap hE dE

end Marginals

end PhiMeans.ChoiceFree
