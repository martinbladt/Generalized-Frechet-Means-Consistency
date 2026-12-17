module

import all PHI1Paper.CanonicalRay
import all PHI1Paper.CanonicalTracks
import all PHI1Paper.MetricSegments
import all PHI1Paper.RadialIntervals
import all PHI1Paper.UnlimitedIntervals
meta import PHI1ACFree.Audits.Engine

set_option maxHeartbeats 3000000 in
set_option pp.explicit true in
set_option pp.universes true in
set_option pp.fullNames true in
run_cmd do
  PHI1ACFree.Audits.runAudit
    #[`propext, `Quot.sound]
    #[`PHI1Paper.CanonicalRay, `PHI1Paper.CanonicalTracks, `PHI1Paper.MetricSegments, `PHI1Paper.RadialIntervals, `PHI1Paper.UnlimitedIntervals]
    #[`PhiMeans.ChoiceFree.PHI1.Hausdorff.Track.Comparable, `PhiMeans.ChoiceFree.PHI1.Hausdorff.Track.Family, `PhiMeans.ChoiceFree.PHI1.Hausdorff.Track.Family.level, `PhiMeans.ChoiceFree.PHI1.Hausdorff.Track.Family.narrowing, `PhiMeans.ChoiceFree.PHI1.Hausdorff.Track.Family.ordered, `PhiMeans.ChoiceFree.PHI1.Hausdorff.Track.Family.speed, `PhiMeans.ChoiceFree.PHI1.Hausdorff.Track.Family.unique_at, `PhiMeans.ChoiceFree.PHI1.Hausdorff.Track.RayGraph, `PhiMeans.ChoiceFree.PHI1.Hausdorff.Track.Reaches, `PhiMeans.ChoiceFree.PHI1.Hausdorff.Track.Reverses, `PhiMeans.ChoiceFree.PHI1.Hausdorff.Track.SegmentGraph, `PhiMeans.ChoiceFree.PHI1.Hausdorff.Track.Unlimited, `PhiMeans.ChoiceFree.PHI1.Hausdorff.Track.actual, `PhiMeans.ChoiceFree.PHI1.Hausdorff.Track.between_closed, `PhiMeans.ChoiceFree.PHI1.Hausdorff.Track.candidates, `PhiMeans.ChoiceFree.PHI1.Hausdorff.Track.center_of_swaps, `PhiMeans.ChoiceFree.PHI1.Hausdorff.Track.compact_filter, `PhiMeans.ChoiceFree.PHI1.Hausdorff.Track.comparable_closed, `PhiMeans.ChoiceFree.PHI1.Hausdorff.Track.graphAt, `PhiMeans.ChoiceFree.PHI1.Hausdorff.Track.graph_center, `PhiMeans.ChoiceFree.PHI1.Hausdorff.Track.inherited, `PhiMeans.ChoiceFree.PHI1.Hausdorff.Track.interpolate, `PhiMeans.ChoiceFree.PHI1.Hausdorff.Track.intersection, `PhiMeans.ChoiceFree.PHI1.Hausdorff.Track.interval, `PhiMeans.ChoiceFree.PHI1.Hausdorff.Track.joined, `PhiMeans.ChoiceFree.PHI1.Hausdorff.Track.levels, `PhiMeans.ChoiceFree.PHI1.Hausdorff.Track.narrow, `PhiMeans.ChoiceFree.PHI1.Hausdorff.Track.nested, `PhiMeans.ChoiceFree.PHI1.Hausdorff.Track.orient, `PhiMeans.ChoiceFree.PHI1.Hausdorff.Track.pathSet, `PhiMeans.ChoiceFree.PHI1.Hausdorff.Track.precedes_distance, `PhiMeans.ChoiceFree.PHI1.Hausdorff.Track.precedes_self, `PhiMeans.ChoiceFree.PHI1.Hausdorff.Track.precedes_trans, `PhiMeans.ChoiceFree.PHI1.Hausdorff.Track.rational_ray, `PhiMeans.ChoiceFree.PHI1.Hausdorff.Track.ray, `PhiMeans.ChoiceFree.PHI1.Hausdorff.Track.ray_graph, `PhiMeans.ChoiceFree.PHI1.Hausdorff.Track.ray_growth, `PhiMeans.ChoiceFree.PHI1.Hausdorff.Track.reaches_closed, `PhiMeans.ChoiceFree.PHI1.Hausdorff.Track.segment_center, `PhiMeans.ChoiceFree.PHI1.Hausdorff.Track.segment_graph, `PhiMeans.ChoiceFree.PHI1.Hausdorff.Track.starts, `PhiMeans.ChoiceFree.PHI1.Hausdorff.Track.step, `PhiMeans.ChoiceFree.PHI1.Hausdorff.Track.swap, `PhiMeans.ChoiceFree.PHI1.Hausdorff.Track.total, `PhiMeans.ChoiceFree.PHI1.Hausdorff.Track.total_one, `PhiMeans.ChoiceFree.PHI1.Hausdorff.Track.unbounded_family, `PhiMeans.ChoiceFree.PHI1.Hausdorff.Track.unlimited_closed, `PhiMeans.ChoiceFree.PHI1.Hausdorff.Track.unlimited_next]
    true "PHI1Paper.Audits.DeltaSegments9"
