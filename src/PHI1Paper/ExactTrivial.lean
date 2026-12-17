module
public import PHI1Paper.FourSymmetryTest
public import PHI1Paper.WitnessTrivial

@[expose] public section
namespace PHI1Paper.Quartic.Trivial
set_option maxHeartbeats 20000000
set_option maxRecDepth 10000
attribute [local instance 4000] PHI1Paper.Quartic.allDec PHI1Paper.Quartic.exDec

theorem symmetry : Scanned (CheckSym sample unit4) := by
  unfold Scanned
  decide

theorem occurrence (em : ∀ p : Prop, p ∨ ¬p) : Found unit4 :=
  found em sample inputs (valid em) _ symmetry

end PHI1Paper.Quartic.Trivial
