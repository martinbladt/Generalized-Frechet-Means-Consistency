module

public import PHI1Paper.RayConverse

@[expose] public section

namespace PhiMeans.ChoiceFree.PHI1
open Set BracketedReal
set_option autoImplicit false
local notation "C" => CutReal
local notation "Q" => ConstructiveRational

/-- The canonical rational ray makes the actual probability counterexample
available on the native Borel real line without geometric data as a premise. -/
theorem exists_probability_finite_not_everywhere_on_realLine
    (em : ∀ P : Prop, P ∨ ¬ P) (φ : C → C) (hφ : AdmissibleLoss φ)
    (hNo : ¬ HasFiniteCutStepGrowth φ 1) :
    letI : MeasurableSpace C := cutBorelSpace cutDistanceData
    ∃ μ : CutMeasure C, μ.total = 1 ∧
      FiniteSomewhere μ cutDistanceData φ ∧ ¬ (∀ x, FiniteAt μ cutDistanceData φ x) := by
  letI : MeasurableSpace C := cutBorelSpace cutDistanceData
  exact exists_probability_finite_not_everywhere_on_ray em cutDistanceData
    (fun t => ofBase t.1) cutRealUnitRationalRay
    (cutBorel_measurable_singleton cutDistanceData em) φ hφ hNo

/-- Exact characterization on the native Borel real line. All probability
measures and objectives are the actual countably additive lower-integral ones. -/
theorem lemFinite_realLine_characterization
    (em : ∀ P : Prop, P ∨ ¬ P) (φ : C → C) (hφ : AdmissibleLoss φ) :
    letI : MeasurableSpace C := cutBorelSpace cutDistanceData
    HasFiniteCutStepGrowth φ 1 ↔
      ∀ μ : CutMeasure C, μ.total = 1 → FiniteSomewhere μ cutDistanceData φ →
        ∀ x, FiniteAt μ cutDistanceData φ x := by
  letI : MeasurableSpace C := cutBorelSpace cutDistanceData
  constructor
  · intro hGrowth μ _hProb hSome
    exact lemFinite_forward em μ cutDistanceData φ ⟨hφ,hGrowth⟩ hSome
  · intro hAll
    exact (lemFinite_converse_on_Borel_ray em cutDistanceData
      (fun t => ofBase t.1) cutRealUnitRationalRay φ hφ hAll).growth

end PhiMeans.ChoiceFree.PHI1
