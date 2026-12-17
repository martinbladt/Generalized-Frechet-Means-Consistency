module

import all PHI1Paper.GateArticle
import all PHI1Paper.GateCarrier
import all PHI1Paper.GateTopology
meta import PHI1ACFree.Audits.Engine

set_option maxHeartbeats 3000000 in
set_option pp.explicit true in
set_option pp.universes true in
set_option pp.fullNames true in
run_cmd do
  PHI1ACFree.Audits.runAudit
    #[`propext, `Quot.sound]
    #[`PHI1Paper.GateArticle, `PHI1Paper.GateCarrier, `PHI1Paper.GateTopology]
    #[`PhiMeans.ChoiceFree.PHI1.Hausdorff.AtlasConstruction.Riemannian, `PhiMeans.ChoiceFree.PHI1.Hausdorff.AtlasConstruction.Riemannian.atlas, `PhiMeans.ChoiceFree.PHI1.Hausdorff.AtlasConstruction.Riemannian.bisector_null, `PhiMeans.ChoiceFree.PHI1.Hausdorff.AtlasConstruction.Riemannian.canonical, `PhiMeans.ChoiceFree.PHI1.Hausdorff.AtlasConstruction.Riemannian.compatible, `PhiMeans.ChoiceFree.PHI1.Hausdorff.AtlasConstruction.Riemannian.connect, `PhiMeans.ChoiceFree.PHI1.Hausdorff.AtlasConstruction.Riemannian.converse, `PhiMeans.ChoiceFree.PHI1.Hausdorff.AtlasConstruction.Riemannian.countable, `PhiMeans.ChoiceFree.PHI1.Hausdorff.AtlasConstruction.Riemannian.exchanges, `PhiMeans.ChoiceFree.PHI1.Hausdorff.AtlasConstruction.Riemannian.geometry, `PhiMeans.ChoiceFree.PHI1.Hausdorff.AtlasConstruction.Riemannian.metric, `PhiMeans.ChoiceFree.PHI1.Hausdorff.AtlasConstruction.Riemannian.metric_exists, `PhiMeans.ChoiceFree.PHI1.Hausdorff.AtlasConstruction.Riemannian.metric_spec, `PhiMeans.ChoiceFree.PHI1.Hausdorff.AtlasConstruction.Riemannian.path_distance, `PhiMeans.ChoiceFree.PHI1.Hausdorff.AtlasConstruction.Riemannian.rays, `PhiMeans.ChoiceFree.PHI1.Hausdorff.AtlasConstruction.Riemannian.same_distance, `PhiMeans.ChoiceFree.PHI1.Hausdorff.AtlasConstruction.Riemannian.symmetric_mean, `PhiMeans.ChoiceFree.PHI1.Hausdorff.AtlasConstruction.indices, `PhiMeans.ChoiceFree.PHI1.Hausdorff.AtlasConstruction.numbered, `PhiMeans.ChoiceFree.PHI1.Hausdorff.AtlasConstruction.open_iff, `PhiMeans.ChoiceFree.PHI1.Hausdorff.AtlasConstruction.small_carrier]
    true "PHI1Paper.Audits.DeltaGate13"
