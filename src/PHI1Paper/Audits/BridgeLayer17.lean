module

import all PHI1Paper.BridgeRat
import all PHI1Paper.BridgeReal
import all PHI1Paper.BridgeMeasure
import all PHI1Paper.BridgeMetric
import all PHI1Paper.BridgeDiametro
import all PHI1Paper.BridgeSampling
meta import PHI1ACFree.Audits.Engine

set_option maxHeartbeats 3000000 in
set_option pp.explicit true in
set_option pp.universes true in
set_option pp.fullNames true in
run_cmd do
  PHI1ACFree.Audits.runAudit
    #[`propext, `Classical.choice, `Quot.sound]
    #[`PHI1Paper.BridgeRat, `PHI1Paper.BridgeReal, `PHI1Paper.BridgeMeasure,
      `PHI1Paper.BridgeMetric, `PHI1Paper.BridgeDiametro, `PHI1Paper.BridgeSampling]
    #[`PHI1Paper.Bridge.realCutEquiv,
      `PHI1Paper.Bridge.toReal_mul,
      `PHI1Paper.Bridge.cutMeasureOf,
      `PHI1Paper.Bridge.cutMeasureOf_total,
      `PHI1Paper.Bridge.toReal_integral,
      `PHI1Paper.Bridge.hasFiniteValue_iff,
      `PHI1Paper.Bridge.toReal_finiteValue,
      `PHI1Paper.Bridge.cutDist,
      `PHI1Paper.Bridge.isOpen_cut_iff,
      `PHI1Paper.Bridge.borelCompatible,
      `PHI1Paper.Bridge.hasFiniteCutOpenSubcovers_of_isCompact,
      `PHI1Paper.Bridge.isCompact_of_hasFiniteCutOpenSubcovers,
      `PHI1Paper.Bridge.properMetric,
      `PHI1Paper.Bridge.FiniteGrowthLossR.finiteGrowthLoss,
      `PHI1Paper.Bridge.finiteAt_iff,
      `PHI1Paper.Bridge.meanSet_eq,
      `PHI1Paper.Bridge.diametro_mathlib,
      `PHI1Paper.Bridge.cutMeasureOf_map,
      `PHI1Paper.Bridge.cutEventIndependent_of_indepFun,
      `PHI1Paper.Bridge.isCompleteCutMeasure_of_isComplete,
      `PHI1Paper.Bridge.argmin_eq_empMeanSet,
      `PHI1Paper.Bridge.consistency_mathlib,
      `PHI1Paper.Bridge.hasLossOpenSubcovers_cutFun,
      `PHI1Paper.Bridge.uniformConsistency_mathlib]
    true "PHI1Paper.Audits.BridgeLayer17"
