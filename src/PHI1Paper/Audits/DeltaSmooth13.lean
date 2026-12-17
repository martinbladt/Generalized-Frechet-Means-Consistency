module

import all PHI1Paper.SmoothPaths
meta import PHI1ACFree.Audits.Engine

set_option maxHeartbeats 3000000 in
set_option pp.explicit true in
set_option pp.universes true in
set_option pp.fullNames true in
run_cmd do
  PHI1ACFree.Audits.runAudit
    #[`propext, `Quot.sound]
    #[`PHI1Paper.SmoothPaths]
    #[`PhiMeans.ChoiceFree.PHI1.Hausdorff.AtlasConstruction.Chords, `PhiMeans.ChoiceFree.PHI1.Hausdorff.AtlasConstruction.Chords.smooth, `PhiMeans.ChoiceFree.PHI1.Hausdorff.AtlasConstruction.IsLengthInfimum, `PhiMeans.ChoiceFree.PHI1.Hausdorff.AtlasConstruction.Riemannian.chords, `PhiMeans.ChoiceFree.PHI1.Hausdorff.AtlasConstruction.Riemannian.intermediate, `PhiMeans.ChoiceFree.PHI1.Hausdorff.AtlasConstruction.Riemannian.smooth_distance, `PhiMeans.ChoiceFree.PHI1.Hausdorff.AtlasConstruction.SmoothArc, `PhiMeans.ChoiceFree.PHI1.Hausdorff.AtlasConstruction.SmoothLength, `PhiMeans.ChoiceFree.PHI1.Hausdorff.AtlasConstruction.SmoothLength.forget, `PhiMeans.ChoiceFree.PHI1.Hausdorff.AtlasConstruction.as_chord, `PhiMeans.ChoiceFree.PHI1.Hausdorff.AtlasConstruction.chord_journey, `PhiMeans.ChoiceFree.PHI1.Hausdorff.AtlasConstruction.chord_trip, `PhiMeans.ChoiceFree.PHI1.Hausdorff.AtlasConstruction.constant_curve, `PhiMeans.ChoiceFree.PHI1.Hausdorff.AtlasConstruction.local_chords, `PhiMeans.ChoiceFree.PHI1.Hausdorff.AtlasConstruction.shift_blend, `PhiMeans.ChoiceFree.PHI1.Hausdorff.AtlasConstruction.smooth_line]
    true "PHI1Paper.Audits.DeltaSmooth13"
