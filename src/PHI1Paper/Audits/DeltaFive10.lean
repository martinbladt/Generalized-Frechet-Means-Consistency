module

import all PHI1Paper.FiveCoordinates
import all PHI1Paper.FiveEmbedding
import all PHI1Paper.FiveEntries
import all PHI1Paper.FiveProduct
import all PHI1Paper.FiveRationalData
import all PHI1Paper.FiveStabilizer
meta import PHI1ACFree.Audits.Engine

set_option maxHeartbeats 3000000 in
set_option pp.explicit true in
set_option pp.universes true in
set_option pp.fullNames true in
run_cmd do
  PHI1ACFree.Audits.runAudit
    #[`propext, `Quot.sound]
    #[`PHI1Paper.FiveCoordinates, `PHI1Paper.FiveEmbedding, `PHI1Paper.FiveEntries, `PHI1Paper.FiveProduct, `PHI1Paper.FiveRationalData, `PHI1Paper.FiveStabilizer]
    #[`PHI1Paper.DyadicFive.D, `PHI1Paper.DyadicFive.I, `PHI1Paper.DyadicFive.J, `PHI1Paper.DyadicFive.L, `PHI1Paper.DyadicFive.act, `PHI1Paper.DyadicFive.action, `PHI1Paper.DyadicFive.apart, `PHI1Paper.DyadicFive.available, `PHI1Paper.DyadicFive.baseNum, `PHI1Paper.DyadicFive.bits, `PHI1Paper.DyadicFive.cancel_three, `PHI1Paper.DyadicFive.cast_eq, `PHI1Paper.DyadicFive.colour, `PHI1Paper.DyadicFive.colourRow, `PHI1Paper.DyadicFive.column, `PHI1Paper.DyadicFive.compatible, `PHI1Paper.DyadicFive.dden, `PHI1Paper.DyadicFive.definite, `PHI1Paper.DyadicFive.delta, `PHI1Paper.DyadicFive.den, `PHI1Paper.DyadicFive.diagNum, `PHI1Paper.DyadicFive.diagRaw, `PHI1Paper.DyadicFive.diag_one, `PHI1Paper.DyadicFive.dpos, `PHI1Paper.DyadicFive.dyadic, `PHI1Paper.DyadicFive.embedding, `PHI1Paper.DyadicFive.entry, `PHI1Paper.DyadicFive.exact_group, `PHI1Paper.DyadicFive.factorization, `PHI1Paper.DyadicFive.formula, `PHI1Paper.DyadicFive.full_cells, `PHI1Paper.DyadicFive.gden, `PHI1Paper.DyadicFive.gpos, `PHI1Paper.DyadicFive.gramNum, `PHI1Paper.DyadicFive.gramNumRow, `PHI1Paper.DyadicFive.independent, `PHI1Paper.DyadicFive.index, `PHI1Paper.DyadicFive.index_row, `PHI1Paper.DyadicFive.injective, `PHI1Paper.DyadicFive.int_sum, `PHI1Paper.DyadicFive.jointNum, `PHI1Paper.DyadicFive.label, `PHI1Paper.DyadicFive.labels, `PHI1Paper.DyadicFive.lden, `PHI1Paper.DyadicFive.ldl, `PHI1Paper.DyadicFive.lowNum, `PHI1Paper.DyadicFive.lowNumRow, `PHI1Paper.DyadicFive.lower, `PHI1Paper.DyadicFive.lpos, `PHI1Paper.DyadicFive.matrix, `PHI1Paper.DyadicFive.nested, `PHI1Paper.DyadicFive.pairs, `PHI1Paper.DyadicFive.perturbed, `PHI1Paper.DyadicFive.posD, `PHI1Paper.DyadicFive.pos_diag, `PHI1Paper.DyadicFive.product, `PHI1Paper.DyadicFive.rank, `PHI1Paper.DyadicFive.rayOrder, `PHI1Paper.DyadicFive.rays, `PHI1Paper.DyadicFive.reference, `PHI1Paper.DyadicFive.reindex, `PHI1Paper.DyadicFive.root, `PHI1Paper.DyadicFive.root_pos, `PHI1Paper.DyadicFive.row, `PHI1Paper.DyadicFive.rowGram, `PHI1Paper.DyadicFive.row_index, `PHI1Paper.DyadicFive.rows, `PHI1Paper.DyadicFive.scale, `PHI1Paper.DyadicFive.size, `PHI1Paper.DyadicFive.square, `PHI1Paper.DyadicFive.symmetric, `PHI1Paper.DyadicFive.target, `PHI1Paper.DyadicFive.target_iff, `PHI1Paper.DyadicFive.test, `PHI1Paper.DyadicFive.triangle, `PHI1Paper.DyadicFive.unit_diag, `PHI1Paper.DyadicFive.verify]
    true "PHI1Paper.Audits.DeltaFive10"
