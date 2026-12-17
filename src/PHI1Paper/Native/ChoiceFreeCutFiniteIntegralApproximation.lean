module

public import PHI1Paper.FiniteIntegralCore
public import PHI1ACFree.CompactMinimum
public import PHI1Paper.Native.ChoiceFreeCutRelationalTruncation
public import PHI1Paper.Native.ChoiceFreeCutMeasurableScalarOperations
@[expose] public section

/-! # Finite lower integrals: simple residuals and truncation expectations

The unbounded observable is assumed to have a finite lower simple integral.
One simple minorant is obtained inside each proof of an estimate; no sequence
of approximation witnesses and no event membership decisions are selected.
Actual L1 representations are constructed only for canonical bounded
truncations, using uniform relational staircases.
-/

namespace PhiMeans.ChoiceFree.ExtendedCutIntegral

open Set BracketedReal
set_option autoImplicit false
local notation "C" => CutReal
local notation "Q" => ConstructiveRational
local notation "q" => (ofBase : Q → C)

private local instance : IsOrderedRing C := FiniteMeasurablePartition.cutOrderedRing
private local instance (priority := 2000) : IsOrderedRing Q :=
  BracketedReal.orderedRingOfStrictLinearOrder
private local instance (priority := 2000) : NoMaxOrder Q :=
  ⟨fun a => ⟨a + 1, lt_add_of_pos_right a ConstructiveRational.zero_lt_fraction_one⟩⟩
private local instance (priority := 2000) : AddLeftReflectLE C where
  le_of_add_le_add_left {a _ _} h := by
    have H := BracketedReal.add_le_add (le_rfl : -a ≤ -a) h
    simpa only [← _root_.add_assoc, neg_add_cancel, _root_.zero_add] using H
private local instance (priority := 2000) : AddRightReflectLE C where
  le_of_add_le_add_right {a _ _} h := by
    have H := BracketedReal.add_le_add h (le_rfl : -a ≤ -a)
    simpa only [_root_.add_assoc, add_neg_cancel, _root_.add_zero] using H

private theorem approximation_one_pos : HasPositiveLowerBound (1 : C) :=
  ofBase_hasPositiveLowerBound ConstructiveRational.zero_lt_fraction_one

private theorem approximation_two_pos : HasPositiveLowerBound (2 : C) := by
  have H := ofBase_hasPositiveLowerBound (by decide : (0 : Q) < 2)
  have he : q (2 : Q) = (2 : C) := map_natCast (show Q →+* C from ofBaseRingHom) 2
  exact he ▸ H

private theorem approximation_abs_eq_self {x : C} (hx : 0 ≤ x) : cutAbs x = x := by
  have hn : -x ≤ 0 := by
    have H := BracketedReal.add_le_add (le_rfl : -x ≤ -x) hx
    rwa [_root_.add_zero,neg_add_cancel] at H
  rw [cutAbs,posPart_of_nonneg hx,posPart_of_nonpos hn,_root_.add_zero]

variable {X : Type*} [MeasurableSpace X]

/-- A finite lower integral is approximated by one simple minorant at any
given accuracy. The conclusion is an existential proposition. -/
theorem exists_simpleMinorant_near_finiteValue
    (em : ∀ P : Prop, P ∨ ¬ P) (μ : CutMeasure X)
    {f : X → C} (hf : ∀ x, 0 ≤ f x) (hFin : HasFiniteValue μ f)
    {ε : Q} (hε : 0 < ε) :
    ∃ s : CutSimpleFunction X, Minorant f s ∧
      finiteValue em μ f hf hFin ≤ s.integral μ + q ε := by
  let I := finiteValue em μ f hf hFin
  rcases em (∃ s : CutSimpleFunction X, Minorant f s ∧ I ≤ s.integral μ + q ε) with h | h
  · exact h
  · have hsmall : I ≤ I - q ε := (finiteValue_spec em μ hf hFin).2 _ (by
      intro s hs
      apply le_sub_iff_add_le.mpr
      exact FiniteMeasurablePartition.cut_le_of_not_ge (fun hh => h ⟨s,hs,hh⟩))
    have hbad : I + q ε ≤ I := by
      have H := BracketedReal.add_le_add hsmall (le_rfl : q ε ≤ q ε)
      simpa only [sub_add_cancel] using H
    exact (PHI1ACFree.CompactAnalysis.cut_positive_gap_irrefl hε hbad).elim

/-- The residual of a nonnegative simple minorant is finite. -/
theorem hasFiniteValue_simpleResidual (μ : CutMeasure X)
    {f : X → C} (hFin : HasFiniteValue μ f)
    {s : CutSimpleFunction X} (hs : Minorant f s) :
    HasFiniteValue μ (fun x => f x - s.toFun x) :=
  hasFiniteValue_mono μ hFin (fun x => sub_le_self _ (hs x).1)

/-- Add a minorant of the residual to the original simple minorant.
This estimate needs no measurability assumption on the residual. -/
theorem finiteValue_simpleResidual_add_le
    (em : ∀ P : Prop, P ∨ ¬ P) (μ : CutMeasure X)
    {f : X → C} (hf : ∀ x, 0 ≤ f x) (hFin : HasFiniteValue μ f)
    (s : CutSimpleFunction X) (hs : Minorant f s)
    (hR : HasFiniteValue μ (fun x => f x-s.toFun x)) :
    finiteValue em μ (fun x => f x-s.toFun x)
      (fun x => sub_nonneg.mpr (hs x).2) hR + s.integral μ ≤
      finiteValue em μ f hf hFin := by
  apply (le_sub_iff_add_le.mp ?_)
  apply (finiteValue_spec em μ (fun x => sub_nonneg.mpr (hs x).2) hR).2
  intro t ht
  have hst : Minorant f (s.add t) := by
    intro x
    change 0 ≤ s.toFun x+t.toFun x ∧ s.toFun x+t.toFun x ≤ f x
    refine ⟨BracketedReal.add_nonneg (hs x).1 (ht x).1,?_⟩
    exact (BracketedReal.add_le_add (le_rfl : s.toFun x ≤ s.toFun x) (ht x).2).trans_eq
      (by ring)
  have H := (finiteValue_spec em μ hf hFin).1 (s.add t) hst
  rw [CutSimpleFunction.integral_add] at H
  apply le_sub_iff_add_le.mpr
  simpa only [_root_.add_comm (t.integral μ) (s.integral μ)] using H

/-- Small first-moment residual from one simple minorant, with no supplied
unbounded L1 representation. -/
theorem exists_simpleMinorant_residual_small
    (em : ∀ P : Prop, P ∨ ¬ P) (μ : CutMeasure X)
    {f : X → C} (hf : ∀ x, 0 ≤ f x) (hFin : HasFiniteValue μ f)
    {ε : Q} (hε : 0 < ε) :
    ∃ s : CutSimpleFunction X, ∃ hs : Minorant f s,
      ∃ hR : HasFiniteValue μ (fun x => f x-s.toFun x),
        finiteValue em μ (fun x => f x-s.toFun x)
          (fun x => sub_nonneg.mpr (hs x).2) hR ≤ q ε := by
  obtain ⟨s,hs,hNear⟩ := exists_simpleMinorant_near_finiteValue em μ hf hFin hε
  let hR := hasFiniteValue_simpleResidual μ hFin hs
  refine ⟨s,hs,hR,?_⟩
  have H := (finiteValue_simpleResidual_add_le em μ hf hFin s hs hR).trans hNear
  have H' := H.trans_eq (_root_.add_comm (s.integral μ) (q ε))
  exact le_of_add_le_add_right H'

/-- Pointwise equality gives equality of the actual finite values. -/
theorem finiteValue_congr (em : ∀ P : Prop, P ∨ ¬ P) (μ : CutMeasure X)
    {f g : X → C} (hf : ∀ x, 0 ≤ f x) (hg : ∀ x, 0 ≤ g x)
    (hF : HasFiniteValue μ f) (hG : HasFiniteValue μ g) (hEq : ∀ x, f x = g x) :
    finiteValue em μ f hf hF = finiteValue em μ g hg hG :=
  BracketedReal.le_antisymm
    (finiteValue_mono em μ hf hg hF hG (fun x => (hEq x).le))
    (finiteValue_mono em μ hg hf hG hF (fun x => (hEq x).symm.le))

private theorem approximation_nat_mono {m n : ℕ} (h : m ≤ n) : (m : C) ≤ n := by
  induction h with
  | refl => exact le_rfl
  | @step n _ ih =>
    apply ih.trans
    rw [Nat.cast_succ]
    exact le_add_of_nonneg_right approximation_one_pos.nonneg

/-- One integer upper bound for a single finite simple function. -/
theorem finiteSimple_exists_nat_upper_bound (s : CutSimpleFunction X) :
    ∃ N : ℕ, ∀ x, s.toFun x ≤ (N : C) := by
  obtain ⟨B,_,hB⟩ := s.exists_rational_upper_bound
  obtain ⟨N,hN⟩ := Archimedean.arch B (by decide : (0 : Q) < 1)
  have hBN : B ≤ (N : Q) := by simpa only [nsmul_one] using hN
  refine ⟨N,fun x => (hB x).trans ?_⟩
  rw [← map_natCast (show Q →+* C from ofBaseRingHom) N]
  exact ofBase_le_iff.mpr hBN

private theorem partialIndicators_nonnegative (em : ∀ P : Prop, P ∨ ¬ P)
    (E : ℕ → Set X) (hE : ∀ k, MeasurableSet (E k)) (n : ℕ) (x : X) :
    0 ≤ (CutSimpleFunction.partialIndicatorsOfEM E hE em n).toFun x := by
  induction n with
  | zero => exact le_rfl
  | succ n ih =>
    change 0 ≤ (CutSimpleFunction.partialIndicatorsOfEM E hE em n).toFun x +
      (CutSimpleFunction.relationalIndicator em (E n) (hE n) 1).toFun x
    apply BracketedReal.add_nonneg ih
    rcases em (x ∈ E n) with hx | hx
    · rw [CutSimpleFunction.relationalIndicator_mem em _ _ _ hx]
      exact approximation_one_pos.nonneg
    · rw [CutSimpleFunction.relationalIndicator_not_mem em _ _ _ hx]

/-- Integer exceedance probabilities have uniformly small block tails
from the actual finite first lower integral. -/
theorem finiteValue_integerTail_small
    (em : ∀ P : Prop, P ∨ ¬ P) (μ : CutMeasure X)
    {f : X → C} (hf : ∀ x, 0 ≤ f x) (hFin : HasFiniteValue μ f)
    (E : ℕ → Set X) (hE : ∀ k, MeasurableSet (E k))
    (hTail : ∀ k x, x ∈ E k → ((k+1 : ℕ) : C) ≤ cutAbs (f x)) :
    ∀ ε : Q, 0 < ε → ∃ N : ℕ, ∀ n : ℕ,
      partialSum (fun k => μ.value (E (N+k)) (hE (N+k))) n ≤ q ε := by
  intro ε hε
  obtain ⟨s,hs,hR,hSmall⟩ := exists_simpleMinorant_residual_small em μ hf hFin hε
  obtain ⟨N,hN⟩ := finiteSimple_exists_nat_upper_bound s
  refine ⟨N,fun n => ?_⟩
  let t := CutSimpleFunction.partialIndicatorsOfEM (fun k => E (N+k))
    (fun k => hE (N+k)) em n
  have ht : Minorant (fun x => f x-s.toFun x) t := by
    intro x
    refine ⟨partialIndicators_nonnegative em _ _ n x,?_⟩
    have H := CutSimpleFunction.partialIndicatorsOfEM_le_absoluteResidual
      (fun k => E (N+k)) (fun k => hE (N+k)) em N n x (hN x)
      (fun k hx => by
        simpa only [approximation_abs_eq_self (hf x)] using hTail (N+k) x hx)
    rw [show f x+(-1)*s.toFun x = f x-s.toFun x by ring,
      approximation_abs_eq_self (sub_nonneg.mpr (hs x).2)] at H
    exact H
  have H := ((finiteValue_spec em μ (fun x => sub_nonneg.mpr (hs x).2) hR).1 t ht).trans hSmall
  rw [← CutSimpleFunction.integral_partialIndicatorsOfEM μ
    (E := fun k => E (N+k)) (hE := fun k => hE (N+k)) (em := em) n]
  exact H

/-- The canonical hard truncation of a nonnegative function remains
nonnegative and never exceeds that function. -/
theorem finiteIntegerTruncation_nonnegative_le
    (em : ∀ P : Prop, P ∨ ¬ P) {f : X → C} (hf : ∀ x, 0 ≤ f x)
    (hE : ∀ k, MeasurableSet (integerTruncationEvent f k)) (n : ℕ) (x : X) :
    0 ≤ relationalIntegerTruncation f n hE em x ∧
      relationalIntegerTruncation f n hE em x ≤ f x := by
  rcases em (x ∈ integerTruncationEvent f n) with hx | hx
  · rw [relationalIntegerTruncation_of_mem f n hE em hx]
    exact ⟨le_rfl,hf x⟩
  · rw [relationalIntegerTruncation_of_not_mem f n hE em hx]
    exact ⟨hf x,le_rfl⟩

/-- Bounded truncations have explicitly constructed L1 representations.
No representation of the original unbounded observable is an input. -/
def finiteIntegerTruncationRepresentation
    (em : ∀ P : Prop, P ∨ ¬ P) (μ : CutMeasure X)
    {f : X → C} (hf : ∀ x, 0 ≤ f x) (hm : HasMeasurableCutLowerRays f)
    (hE : ∀ k, MeasurableSet (integerTruncationEvent f k)) (n : ℕ) :
    SimpleL1Representation μ (relationalIntegerTruncation f n hE em) :=
  HasMeasurableCutThresholds.boundedL1 em
    (HasMeasurableCutLowerRays.thresholds em
      (HasMeasurableCutLowerRays.integerTruncate em hm hE n)) μ
    (fun x => (finiteIntegerTruncation_nonnegative_le em hf hE n x).1)
    (fun x => (le_cutAbs _).trans (cutAbs_relationalIntegerTruncation_le f n hE em x))

theorem hasFiniteValue_integerTruncationError
    (em : ∀ P : Prop, P ∨ ¬ P) (μ : CutMeasure X)
    {f : X → C} (hf : ∀ x, 0 ≤ f x) (hFin : HasFiniteValue μ f)
    (hE : ∀ k, MeasurableSet (integerTruncationEvent f k)) (n : ℕ) :
    HasFiniteValue μ (fun x => f x-relationalIntegerTruncation f n hE em x) :=
  hasFiniteValue_mono μ hFin (fun x => sub_le_self _
    (finiteIntegerTruncation_nonnegative_le em hf hE n x).1)

/-- The actual lower integral of the nonnegative truncation error tends
to zero. Only one bounded simple minorant is used at each accuracy. -/
theorem finiteIntegerTruncation_error_small
    (em : ∀ P : Prop, P ∨ ¬ P) (μ : CutMeasure X)
    {f : X → C} (hf : ∀ x, 0 ≤ f x) (hFin : HasFiniteValue μ f)
    (hE : ∀ k, MeasurableSet (integerTruncationEvent f k)) :
    ∀ ε : Q, 0 < ε → ∃ N : ℕ, ∀ n ≥ N,
      finiteValue em μ (fun x => f x-relationalIntegerTruncation f n hE em x)
        (fun x => sub_nonneg.mpr (finiteIntegerTruncation_nonnegative_le em hf hE n x).2)
        (hasFiniteValue_integerTruncationError em μ hf hFin hE n) ≤ q ε := by
  intro ε hε
  obtain ⟨δ,hδ,hδε⟩ := UniformSimpleApproximation.exists_rational_half hε
  obtain ⟨s,hs,hR,hSmall⟩ := exists_simpleMinorant_residual_small em μ hf hFin hδ
  obtain ⟨N,hN⟩ := finiteSimple_exists_nat_upper_bound (s.smul 2)
  refine ⟨N,fun n hn => ?_⟩
  have hDom : ∀ x, f x-relationalIntegerTruncation f n hE em x ≤
      2*(f x-s.toFun x)+0 := by
    intro x
    rw [_root_.add_zero]
    rcases em (x ∈ integerTruncationEvent f n) with hx | hx
    · rw [relationalIntegerTruncation_of_mem f n hE em hx,sub_zero]
      have hHigh : ((n+1 : ℕ) : C) ≤ f x := by
        change ((n+1 : ℕ) : C) ≤ cutAbs (f x) at hx
        simpa only [approximation_abs_eq_self (hf x)] using hx
      have hTwoS : s.toFun x+s.toFun x ≤ f x := by
        have H := (hN x).trans ((approximation_nat_mono (Nat.le_succ_of_le hn)).trans hHigh)
        change 2*s.toFun x ≤ f x at H
        simpa only [two_mul] using H
      calc
        f x ≤ f x+(f x-(s.toFun x+s.toFun x)) := le_add_of_nonneg_right (sub_nonneg.mpr hTwoS)
        _ = 2*(f x-s.toFun x) := by ring
    · rw [relationalIntegerTruncation_of_not_mem f n hE em hx,sub_self]
      exact mul_nonneg approximation_two_pos.nonneg (sub_nonneg.mpr (hs x).2)
  have H := finiteValue_le_affine em μ (fun x => sub_nonneg.mpr (hs x).2)
    (fun x => sub_nonneg.mpr (finiteIntegerTruncation_nonnegative_le em hf hE n x).2)
    hR (hasFiniteValue_integerTruncationError em μ hf hFin hE n)
    approximation_two_pos (le_rfl : (0 : C) ≤ 0) hDom
  rw [zero_mul,_root_.add_zero] at H
  calc
    _ ≤ 2*finiteValue em μ (fun x => f x-s.toFun x) (fun x => sub_nonneg.mpr (hs x).2) hR := H
    _ ≤ 2*q δ := mul_le_mul_of_nonneg_left hSmall approximation_two_pos.nonneg
    _ = q ε := by rw [two_mul,← ofBase_add,hδε]

/-- Expectations of the canonical bounded truncations converge to the
finite lower integral of the original nonnegative observable. -/
theorem integral_finiteIntegerTruncation_converges
    (em : ∀ P : Prop, P ∨ ¬ P) (μ : CutMeasure X)
    {f : X → C} (hf : ∀ x, 0 ≤ f x) (hm : HasMeasurableCutLowerRays f)
    (hFin : HasFiniteValue μ f)
    (hE : ∀ k, MeasurableSet (integerTruncationEvent f k)) :
    CutConvergesTo (fun n => (finiteIntegerTruncationRepresentation em μ hf hm hE n).integral)
      (finiteValue em μ f hf hFin) := by
  intro ε hε
  obtain ⟨N,hN⟩ := finiteIntegerTruncation_error_small em μ hf hFin hE ε hε
  refine ⟨N,fun n hn => ?_⟩
  let g := relationalIntegerTruncation f n hE em
  let B := finiteIntegerTruncationRepresentation em μ hf hm hE n
  have hg : ∀ x, 0 ≤ g x := fun x => (finiteIntegerTruncation_nonnegative_le em hf hE n x).1
  have hgf : ∀ x, g x ≤ f x := fun x => (finiteIntegerTruncation_nonnegative_le em hf hE n x).2
  have hgm : HasMeasurableCutThresholds g := HasMeasurableCutLowerRays.thresholds em
    (HasMeasurableCutLowerRays.integerTruncate em hm hE n)
  let e := fun x => f x-g x
  have he : ∀ x, 0 ≤ e x := fun x => sub_nonneg.mpr (hgf x)
  have hem : HasMeasurableCutThresholds e := HasMeasurableCutLowerRays.thresholds em
    (HasMeasurableCutLowerRays.sub em hm (HasMeasurableCutLowerRays.integerTruncate em hm hE n))
  let hG := hasFiniteValue_of_representation μ B
  let hEFin := hasFiniteValue_integerTruncationError em μ hf hFin hE n
  have hB : finiteValue em μ g hg hG = B.integral := finiteValue_eq_representation em μ hg hgm B hG
  have hUpper : B.integral ≤ finiteValue em μ f hf hFin := by
    rw [← hB]
    exact finiteValue_mono em μ hg hf hG hFin hgf
  let hSum := hasFiniteValue_add em μ hg he hgm hem hG hEFin
  have hSumEq : finiteValue em μ (fun x => g x+e x)
      (fun x => BracketedReal.add_nonneg (hg x) (he x)) hSum = finiteValue em μ f hf hFin :=
    finiteValue_congr em μ _ hf hSum hFin (fun x => by dsimp [e]; ring)
  have hAdd := finiteValue_add em μ hg he hgm hem hG hEFin hSum
  rw [hSumEq,hB] at hAdd
  constructor
  · exact hUpper.trans (le_add_of_nonneg_right (ofBase_le_iff.mpr hε.le))
  · rw [hAdd]
    exact BracketedReal.add_le_add le_rfl (hN n hn)

end PhiMeans.ChoiceFree.ExtendedCutIntegral
