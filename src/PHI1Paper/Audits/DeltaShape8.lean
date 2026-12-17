module

import all PHI1Paper.CyclicApex
import all PHI1Paper.CyclicLift
import all PHI1Paper.CyclicTurn
meta import PHI1ACFree.Audits.Engine

set_option maxHeartbeats 3000000 in
set_option pp.explicit true in
set_option pp.universes true in
set_option pp.fullNames true in
run_cmd do
  PHI1ACFree.Audits.runAudit
    #[`propext, `Quot.sound]
    #[`PHI1Paper.CyclicApex, `PHI1Paper.CyclicLift, `PHI1Paper.CyclicTurn]
    #[`PHI1Paper.Shape.CyclicData, `PHI1Paper.Shape.Frame, `PHI1Paper.Shape.cancel_pos, `PHI1Paper.Shape.cases3, `PHI1Paper.Shape.cycle, `PHI1Paper.Shape.cycles, `PHI1Paper.Shape.cyclic_apex, `PHI1Paper.Shape.dot3, `PHI1Paper.Shape.first, `PHI1Paper.Shape.four_lift, `PHI1Paper.Shape.frame_of_cycle, `PHI1Paper.Shape.half2, `PHI1Paper.Shape.hlf, `PHI1Paper.Shape.move12, `PHI1Paper.Shape.no_axis, `PHI1Paper.Shape.no_three_lift, `PHI1Paper.Shape.perpendicular_zero, `PHI1Paper.Shape.pole, `PHI1Paper.Shape.pos3, `PHI1Paper.Shape.pos6, `PHI1Paper.Shape.root_positive, `PHI1Paper.Shape.rotated, `PHI1Paper.Shape.sin_sq, `PHI1Paper.Shape.six, `PHI1Paper.Shape.sn, `PHI1Paper.Shape.three, `PHI1Paper.Shape.turn, `PHI1Paper.Shape.turn_combine, `PHI1Paper.Shape.turn_cube, `PHI1Paper.Shape.turn_dot, `PHI1Paper.Shape.turn_first, `PHI1Paper.Shape.turn_linear, `PHI1Paper.Shape.turn_twice, `PHI1Paper.Shape.up, `PHI1Paper.Shape.up_cube, `PHI1Paper.Shape.up_dot]
    true "PHI1Paper.Audits.DeltaShape8"
