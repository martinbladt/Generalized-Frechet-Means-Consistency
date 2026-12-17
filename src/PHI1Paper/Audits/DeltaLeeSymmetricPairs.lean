module

import all Lee.SymmetricPairs
meta import PHI1ACFree.Audits.Engine

set_option maxHeartbeats 3000000 in
set_option pp.explicit true in
set_option pp.universes true in
set_option pp.fullNames true in
run_cmd do
  PHI1ACFree.Audits.runAudit
    #[`propext, `Quot.sound]
    #[`Lee.SymmetricPairs]
    #[`Lee.Lie.JointEigenspaces.lie_triple_family, `Lee.Lie.SymmetricPair.existsUnique_decomposition, `Lee.Lie.SymmetricPair.lie_triple_antiFixed]
    true "PHI1Paper.Audits.DeltaLeeSymmetricPairs"
