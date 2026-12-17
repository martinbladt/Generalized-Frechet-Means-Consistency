module

public import PHI1Paper.TrigPi
public import PHI1Paper.TrigAddition

@[expose] public section

/-! # Trigonometric reflection at the constructive half-period -/

namespace PhiMeans.ChoiceFree.CutEuclidean

/-- Sine is symmetric under reflection of its half-period. -/
theorem cutSin_cutPi_sub (x : CutReal) : cutSin (cutPi - x) = cutSin x := by
  rw [sub_eq_add_neg, cutSin_add, cutSin_cutPi, cutCos_cutPi, cutSin_neg, zero_mul, zero_add]
  ring

/-- Cosine is antisymmetric under reflection of its half-period. -/
theorem cutCos_cutPi_sub (x : CutReal) : cutCos (cutPi - x) = -cutCos x := by
  rw [sub_eq_add_neg, cutCos_add, cutSin_cutPi, cutCos_cutPi, cutCos_neg, zero_mul, sub_zero]
  ring

end PhiMeans.ChoiceFree.CutEuclidean
