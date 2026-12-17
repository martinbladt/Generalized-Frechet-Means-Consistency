module

public import PHI1Paper.Native.ChoiceFreeCutMeasurableScalarOperations
public import PHI1Paper.Native.ChoiceFreeCutIntegrableSLLNOfEM
@[expose] public section

/-! # The represented scalar strong law for measurable observables

The threshold and dyadic-event measurability assumptions of the relational
strong law are discharged by measurable scalar arithmetic.  The remaining
inputs are the supplied finite probability measures, a signed observable
with measurable rational rays and an L1 representation, and measurable,
pairwise independent samples with the prescribed common marginal.
Neither a product probability nor an L1 representation is constructed here.
-/

namespace PhiMeans.ChoiceFree

open Set BracketedReal
set_option autoImplicit false
local notation "C" => CutReal
local notation "Q" => ConstructiveRational

variable {X Ω : Type*} [MeasurableSpace X] [MeasurableSpace Ω]

/-- Finite empirical deviations of measurable cut observables are measurable.
The deterministic center may be any actual cut, with no numerical bracket
schedule attached to it. -/
theorem measurable_dyadicAverageDeviation_of_lowerRays
    (em : ∀ P : Prop, P ∨ ¬ P) {a : ℕ → Ω → C}
    (ha : ∀ i, HasMeasurableCutLowerRays (a i)) (target : ℕ → C)
    (ε : Q) (j k : ℕ) : MeasurableSet (dyadicAverageDeviation a target ε j k) := by
  let n := (j+1)*2^k
  exact HasMeasurableCutLowerRays.thresholds em
    (HasMeasurableCutLowerRays.absolute em
      (HasMeasurableCutLowerRays.sub em
        (HasMeasurableCutLowerRays.average em ha n)
        (HasMeasurableCutLowerRays.const em (target n)))) ε

/-- Signed scalar SLLN with its auxiliary event-measurability hypotheses
derived from the observable's rational-ray measurability. -/
theorem cutAverage_almostSure_converges_of_pairwiseIndependent_measurableIntegrable
    {μ : CutMeasure X} (ν : CutMeasure Ω) {f : X → C}
    (A : SimpleL1Representation μ f) (hf : HasMeasurableCutLowerRays f)
    (hprob : μ.total = 1)
    (T : ℕ → Ω → X) (hT : ∀ k, Measurable (T k))
    (hMap : ∀ k, ν.map (T k) (hT k) = μ)
    (hind : ∀ i j, i ≠ j → CutEventIndependent ν (hT i) (hT j))
    (em : ∀ P : Prop, P ∨ ¬ P) :
    ∃ bad : Set Ω, ∃ hbad : MeasurableSet bad, ν.value bad hbad = 0 ∧
      ∀ ω ∉ bad, CutConvergesTo (cutAverage (fun i => f (T i ω))) A.integral := by
  have hp := HasMeasurableCutLowerRays.positivePart em hf
  have hn := HasMeasurableCutLowerRays.positivePart em (HasMeasurableCutLowerRays.neg em hf)
  let hEpos := HasMeasurableCutLowerRays.integerTail em hp
  let hEneg := HasMeasurableCutLowerRays.integerTail em hn
  apply cutAverage_almostSure_converges_of_pairwiseIndependent_signedIntegrableOfEM
    ν A hprob T hT hMap hind em hEpos hEneg
  · intro s j k
    apply measurable_dyadicAverageDeviation_of_lowerRays em
    intro i
    exact HasMeasurableCutLowerRays.comp
      (HasMeasurableCutLowerRays.integerTruncate em hp hEpos i) (hT i)
  · intro s j k
    apply measurable_dyadicAverageDeviation_of_lowerRays em
    intro i
    exact HasMeasurableCutLowerRays.comp
      (HasMeasurableCutLowerRays.integerTruncate em hn hEneg i) (hT i)

end PhiMeans.ChoiceFree
