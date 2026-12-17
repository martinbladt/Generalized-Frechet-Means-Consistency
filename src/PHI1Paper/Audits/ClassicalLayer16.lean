module

import all PHI1Paper.ClassicalChoice
import all PHI1Paper.ClassicalHopfRinow
import all PHI1Paper.ClassicalWrappers
meta import PHI1ACFree.Audits.Engine

set_option maxHeartbeats 3000000 in
set_option pp.explicit true in
set_option pp.universes true in
set_option pp.fullNames true in
run_cmd do
  PHI1ACFree.Audits.runAudit
    #[`propext, `Classical.choice, `Quot.sound]
    #[`PHI1Paper.ClassicalChoice, `PHI1Paper.ClassicalHopfRinow, `PHI1Paper.ClassicalWrappers]
    #[`PHI1Paper.ClassicalChoice.pointCC,
      `PHI1Paper.ClassicalChoice.hasDescriptions,
      `PHI1Paper.ClassicalHopfRinow.exists_shortcut,
      `PHI1Paper.ClassicalHopfRinow.isCompact_closedBall_of_length,
      `PHI1Paper.ClassicalHopfRinow.properSpace_of_length,
      `PHI1Paper.ClassicalHopfRinow.countable_base_of_length,
      `PHI1Classical.PhiMeans.ChoiceFree.PHI1.Cons_Hausdorff_of_complete,
      `PHI1Classical.PhiMeans.ChoiceFree.PHI1.UnifCons_Hausdorff,
      `PHI1Classical.PhiMeans.ChoiceFree.PHI1.admissible_envelope_arzela_ascoli,
      `PHI1Classical.PhiMeans.ChoiceFree.PHI1.centered_consistency_Hausdorff,
      `PHI1Classical.PhiMeans.ChoiceFree.PHI1.centered_dataDependent_Hausdorff,
      `PHI1Classical.PhiMeans.ChoiceFree.PHI1.ordinary_dataDependent_Hausdorff,
      `PHI1Classical.PhiMeans.ChoiceFree.PHI1.lipschitz,
      `PHI1Classical.PhiMeans.ChoiceFree.PHI1.diametro,
      `PHI1Classical.PhiMeans.ChoiceFree.PHI1.argmin_Hausdorff,
      `PHI1Classical.PhiMeans.ChoiceFree.PHI1.compactGC_errorSup,
      `PHI1Classical.PhiMeans.ChoiceFree.PHI1.compactTight,
      `PHI1Classical.PhiMeans.ChoiceFree.PHI1.compactGCUnif_errorSup,
      `PHI1Classical.PhiMeans.ChoiceFree.PHI1.glivenko_errorSup,
      `PHI1Classical.PhiMeans.ChoiceFree.PHI1.compactTightUnif,
      `PHI1Classical.PhiMeans.ChoiceFree.PHI1.contt_continuousObjectives,
      `PHI1Classical.PhiMeans.ChoiceFree.PHI1.epi_continuousObjectives,
      `PHI1Classical.PhiMeans.ChoiceFree.PHI1.chebyshev,
      `PHI1Classical.PhiMeans.ChoiceFree.PHI1.twoPoint_scale_invariance,
      `PHI1Classical.PhiMeans.ChoiceFree.PHI1.symm_of_strictProfiles_cutBorelMetricSwaps,
      `PHI1Classical.PhiMeans.ChoiceFree.PHI1.powergamma,
      `PHI1Classical.PhiMeans.ChoiceFree.PHI1.lemFinite_forward,
      `PHI1Classical.PhiMeans.ChoiceFree.PHI1.lemFinite_converse_length_of_pointCC,
      `PHI1Classical.PhiMeans.ChoiceFree.PHI1.meanFunction_of_graph,
      `PHI1Classical.PhiMeans.ChoiceFree.PHI1.ordinary_mean_graph,
      `PHI1Classical.PhiMeans.ChoiceFree.PHI1.twoPointInterval_power_existsUnique]
    true "PHI1Paper.Audits.ClassicalLayer16"
