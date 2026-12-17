module

import all PHI1Paper.GeodesicGerms
import all PHI1Paper.GermExchange
import all PHI1Paper.HomogeneousMeans
import all PHI1Paper.SignedGeodesics
import all PHI1Paper.SymmetricGerms
meta import PHI1ACFree.Audits.Engine

set_option maxHeartbeats 3000000 in
set_option pp.explicit true in
set_option pp.universes true in
set_option pp.fullNames true in
run_cmd do
  PHI1ACFree.Audits.runAudit
    #[`propext, `Quot.sound]
    #[`PHI1Paper.GeodesicGerms, `PHI1Paper.GermExchange, `PHI1Paper.HomogeneousMeans, `PHI1Paper.SignedGeodesics, `PHI1Paper.SymmetricGerms]
    #[`PhiMeans.ChoiceFree.PHI1.Hausdorff.Germ.Arm, `PhiMeans.ChoiceFree.PHI1.Hausdorff.Germ.Arm.pre, `PhiMeans.ChoiceFree.PHI1.Hausdorff.Germ.Arm.zero, `PhiMeans.ChoiceFree.PHI1.Hausdorff.Germ.BiInvariant, `PhiMeans.ChoiceFree.PHI1.Hausdorff.Germ.GeodesicSymmetries, `PhiMeans.ChoiceFree.PHI1.Hausdorff.Germ.GraphSymmetries, `PhiMeans.ChoiceFree.PHI1.Hausdorff.Germ.Matches, `PhiMeans.ChoiceFree.PHI1.Hausdorff.Germ.OneMatch, `PhiMeans.ChoiceFree.PHI1.Hausdorff.Germ.Symmetric, `PhiMeans.ChoiceFree.PHI1.Hausdorff.Germ.Transvections, `PhiMeans.ChoiceFree.PHI1.Hausdorff.Germ.Unit, `PhiMeans.ChoiceFree.PHI1.Hausdorff.Germ.arm, `PhiMeans.ChoiceFree.PHI1.Hausdorff.Germ.centre, `PhiMeans.ChoiceFree.PHI1.Hausdorff.Germ.common, `PhiMeans.ChoiceFree.PHI1.Hausdorff.Germ.cross, `PhiMeans.ChoiceFree.PHI1.Hausdorff.Germ.distance, `PhiMeans.ChoiceFree.PHI1.Hausdorff.Germ.exchange, `PhiMeans.ChoiceFree.PHI1.Hausdorff.Germ.geodesic_mean, `PhiMeans.ChoiceFree.PHI1.Hausdorff.Germ.group_mean, `PhiMeans.ChoiceFree.PHI1.Hausdorff.Germ.group_transvections, `PhiMeans.ChoiceFree.PHI1.Hausdorff.Germ.homogeneous_mean, `PhiMeans.ChoiceFree.PHI1.Hausdorff.Germ.inversion_isometry, `PhiMeans.ChoiceFree.PHI1.Hausdorff.Germ.minus, `PhiMeans.ChoiceFree.PHI1.Hausdorff.Germ.nonbranching, `PhiMeans.ChoiceFree.PHI1.Hausdorff.Germ.of_graph_symmetries, `PhiMeans.ChoiceFree.PHI1.Hausdorff.Germ.one_match, `PhiMeans.ChoiceFree.PHI1.Hausdorff.Germ.plus, `PhiMeans.ChoiceFree.PHI1.Hausdorff.Germ.proper_group_mean, `PhiMeans.ChoiceFree.PHI1.Hausdorff.Germ.reverse, `PhiMeans.ChoiceFree.PHI1.Hausdorff.Germ.shorten, `PhiMeans.ChoiceFree.PHI1.Hausdorff.Germ.signed, `PhiMeans.ChoiceFree.PHI1.Hausdorff.Germ.single, `PhiMeans.ChoiceFree.PHI1.Hausdorff.Germ.symm, `PhiMeans.ChoiceFree.PHI1.Hausdorff.Germ.symmetric_graphs, `PhiMeans.ChoiceFree.PHI1.Hausdorff.Germ.to_symmetric, `PhiMeans.ChoiceFree.PHI1.Hausdorff.Germ.transitive, `PhiMeans.ChoiceFree.PHI1.Hausdorff.Germ.transvection_exchange]
    true "PHI1Paper.Audits.DeltaGerm9"
