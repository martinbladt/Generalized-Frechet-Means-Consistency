module
public import PHI1Paper.FourSymmetryTest
public import PHI1Paper.WitnessHalf

@[expose] public section
namespace PHI1Paper.Quartic.Half
set_option maxHeartbeats 20000000
set_option maxRecDepth 10000
attribute [local instance 4000] PHI1Paper.Quartic.allDec PHI1Paper.Quartic.exDec

theorem symmetry : Scanned (CheckSym sample (half4 1)) := by
  unfold Scanned
  decide

theorem occurrence (em : ∀ p : Prop, p ∨ ¬p) : Found (half4 1) :=
  found em sample inputs (valid em) _ symmetry

end PHI1Paper.Quartic.Half
