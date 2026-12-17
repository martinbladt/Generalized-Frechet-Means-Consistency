module

import all PHI1Paper.TailAtoms
import all PHI1Paper.TailCounting
import all PHI1Paper.TailCriterion
import all PHI1Paper.TailObstruction
meta import PHI1ACFree.Audits.Engine

set_option maxHeartbeats 3000000 in
set_option pp.explicit true in
set_option pp.universes true in
set_option pp.fullNames true in
run_cmd do
  PHI1ACFree.Audits.runAudit
    #[`propext, `Quot.sound]
    #[`PHI1Paper.TailAtoms, `PHI1Paper.TailCounting, `PHI1Paper.TailCriterion, `PHI1Paper.TailObstruction]
    #[`PhiMeans.ChoiceFree.PHI1.Hausdorff.TailSelection.Counts, `PhiMeans.ChoiceFree.PHI1.Hausdorff.TailSelection.Escapes, `PhiMeans.ChoiceFree.PHI1.Hausdorff.TailSelection.FiniteHits, `PhiMeans.ChoiceFree.PHI1.Hausdorff.TailSelection.FiniteSelections, `PhiMeans.ChoiceFree.PHI1.Hausdorff.TailSelection.Layered, `PhiMeans.ChoiceFree.PHI1.Hausdorff.TailSelection.ListBound, `PhiMeans.ChoiceFree.PHI1.Hausdorff.TailSelection.Multiple, `PhiMeans.ChoiceFree.PHI1.Hausdorff.TailSelection.Sectors, `PhiMeans.ChoiceFree.PHI1.Hausdorff.TailSelection.Sectors.bounded_laws, `PhiMeans.ChoiceFree.PHI1.Hausdorff.TailSelection.Sectors.necessary, `PhiMeans.ChoiceFree.PHI1.Hausdorff.TailSelection.Sectors.obstruction, `PhiMeans.ChoiceFree.PHI1.Hausdorff.TailSelection.Sectors.select, `PhiMeans.ChoiceFree.PHI1.Hausdorff.TailSelection.converse_probability, `PhiMeans.ChoiceFree.PHI1.Hausdorff.TailSelection.counting, `PhiMeans.ChoiceFree.PHI1.Hausdorff.TailSelection.countingMeasure, `PhiMeans.ChoiceFree.PHI1.Hausdorff.TailSelection.counting_spec, `PhiMeans.ChoiceFree.PHI1.Hausdorff.TailSelection.criterion, `PhiMeans.ChoiceFree.PHI1.Hausdorff.TailSelection.finite_hits, `PhiMeans.ChoiceFree.PHI1.Hausdorff.TailSelection.finite_peak, `PhiMeans.ChoiceFree.PHI1.Hausdorff.TailSelection.finitely_many, `PhiMeans.ChoiceFree.PHI1.Hausdorff.TailSelection.heaviest, `PhiMeans.ChoiceFree.PHI1.Hausdorff.TailSelection.infinite_objective, `PhiMeans.ChoiceFree.PHI1.Hausdorff.TailSelection.integer_gaps, `PhiMeans.ChoiceFree.PHI1.Hausdorff.TailSelection.null_layers, `PhiMeans.ChoiceFree.PHI1.Hausdorff.TailSelection.of_finite_hits, `PhiMeans.ChoiceFree.PHI1.Hausdorff.TailSelection.of_layers, `PhiMeans.ChoiceFree.PHI1.Hausdorff.TailSelection.of_multiple, `PhiMeans.ChoiceFree.PHI1.Hausdorff.TailSelection.probability, `PhiMeans.ChoiceFree.PHI1.Hausdorff.TailSelection.simultaneous]
    true "PHI1Paper.Audits.DeltaTails13"
