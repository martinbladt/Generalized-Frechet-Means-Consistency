module

public import PHI1Paper.AdmissibleLoss
public import PHI1Paper.GrowthCharacteristic
public import PHI1Paper.ExponentialDominion

@[expose] public section

namespace PhiMeans.ChoiceFree.PHI1
open Set BracketedReal
set_option autoImplicit false
local notation "C" => CutReal

/-- Strict increase from zero supplies positivity at every positive radius. -/
theorem AdmissibleLoss.positiveAt {φ : C → C} (hφ : AdmissibleLoss φ)
    (t : PositiveCut) : HasPositiveLowerBound (φ t.1) := by
  have h := hφ.strictlyIncreasing 0 t.1 le_rfl (by simpa only [sub_zero] using t.2)
  simpa only [hφ.zero, sub_zero] using h

/-- PHI1 `powergamma`: the finite unit characteristic is equivalent to
existence of the actual finite supremum at any positive step, and to an
eventual finite bound on the unnormalised ratio. The last condition is the
finite-limsup formulation, expressed without an extended-limsup operator. -/
theorem powergamma (em : ∀ P : Prop, P ∨ ¬ P) {φ : C → C}
    (hφ : AdmissibleLoss φ) (t : PositiveCut) :
    (HasFiniteCutStepGrowth φ 1 ↔
      ∃ γ : C, IsLUB (cutStepGrowthRatios φ t.1 hφ.nonnegative (hφ.positiveAt t)) γ) ∧
    (HasFiniteCutStepGrowth φ 1 ↔ HasEventuallyBoundedCutStepRatio φ t.1) := by
  have hStep := hasFiniteCutStepGrowth_iff hφ.nonnegative (hφ.monotone em)
    cutScaleBalance_onePositive t.2 hφ.positiveAtOne (hφ.positiveAt t)
  exact ⟨hStep.trans (hasFiniteCutStepGrowth_iff_has_characteristic_of_em em
      hφ.zero hφ.nonnegative (hφ.positiveAt t)),
    hStep.trans (hasFiniteCutStepGrowth_iff_eventuallyBoundedRatio_of_em em
      hφ.nonnegative (hφ.monotone em) t.2.nonneg (hφ.positiveAt t))⟩

end PhiMeans.ChoiceFree.PHI1
