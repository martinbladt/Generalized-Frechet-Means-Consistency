module
public import PHI1Paper.FourSymmetryTest
public import PHI1Paper.WitnessThird

@[expose] public section
namespace PHI1Paper.Quartic.Third
set_option maxHeartbeats 20000000
set_option maxRecDepth 10000
attribute [local instance 4000] PHI1Paper.Quartic.allDec PHI1Paper.Quartic.exDec

theorem symmetry : Scanned (CheckSym sample (third4 3)) := by
  unfold Scanned
  decide

theorem occurrence (em : ∀ p : Prop, p ∨ ¬p) : Found (third4 3) :=
  found em sample inputs (valid em) _ symmetry

end PHI1Paper.Quartic.Third
