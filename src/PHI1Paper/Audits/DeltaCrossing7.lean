module

import all PHI1Paper.CrossingCount
import all PHI1Paper.CrossingList
import all PHI1Paper.CrossingMatrices
import all PHI1Paper.CrossingProfiles
import all PHI1Paper.CrossingRegions
meta import PHI1ACFree.Audits.Engine

set_option maxHeartbeats 3000000 in
set_option pp.explicit true in
set_option pp.universes true in
set_option pp.fullNames true in
run_cmd do
  PHI1ACFree.Audits.runAudit
    #[`propext, `Quot.sound]
    #[`PHI1Paper.CrossingCount, `PHI1Paper.CrossingList, `PHI1Paper.CrossingMatrices, `PHI1Paper.CrossingProfiles, `PHI1Paper.CrossingRegions]
    #[`PHI1Paper.Crossing.Family, `PHI1Paper.Crossing.Family.constant, `PHI1Paper.Crossing.Index, `PHI1Paper.Crossing.Orbit, `PHI1Paper.Crossing.Reads, `PHI1Paper.Crossing.Slot, `PHI1Paper.Crossing.Triple, `PHI1Paper.Crossing.align, `PHI1Paper.Crossing.assemble, `PHI1Paper.Crossing.assemble_values, `PHI1Paper.Crossing.code, `PHI1Paper.Crossing.code_injective, `PHI1Paper.Crossing.code_invariant, `PHI1Paper.Crossing.code_mem, `PHI1Paper.Crossing.code_surjective, `PHI1Paper.Crossing.code_symm, `PHI1Paper.Crossing.codes, `PHI1Paper.Crossing.codes_mem, `PHI1Paper.Crossing.codes_unique, `PHI1Paper.Crossing.count, `PHI1Paper.Crossing.count_even, `PHI1Paper.Crossing.count_odd, `PHI1Paper.Crossing.count_series, `PHI1Paper.Crossing.count_step, `PHI1Paper.Crossing.count_sum, `PHI1Paper.Crossing.cross_valid, `PHI1Paper.Crossing.crossing_iff, `PHI1Paper.Crossing.down, `PHI1Paper.Crossing.down_length, `PHI1Paper.Crossing.down_mem, `PHI1Paper.Crossing.down_unique, `PHI1Paper.Crossing.edge, `PHI1Paper.Crossing.empty_codes, `PHI1Paper.Crossing.even_aux, `PHI1Paper.Crossing.exclusive, `PHI1Paper.Crossing.fill, `PHI1Paper.Crossing.firstRow, `PHI1Paper.Crossing.four_leaf_count, `PHI1Paper.Crossing.incPair, `PHI1Paper.Crossing.mapped, `PHI1Paper.Crossing.match_regions, `PHI1Paper.Crossing.matrix_parameters, `PHI1Paper.Crossing.odd_aux, `PHI1Paper.Crossing.orbit_iff, `PHI1Paper.Crossing.ordered_regions, `PHI1Paper.Crossing.paperCode, `PHI1Paper.Crossing.paperValid, `PHI1Paper.Crossing.paper_profile, `PHI1Paper.Crossing.paper_range, `PHI1Paper.Crossing.parameter_iff, `PHI1Paper.Crossing.parameter_orbit, `PHI1Paper.Crossing.parameter_realized, `PHI1Paper.Crossing.parameter_unique, `PHI1Paper.Crossing.parameters, `PHI1Paper.Crossing.positive_iff, `PHI1Paper.Crossing.profile, `PHI1Paper.Crossing.profile_relabel, `PHI1Paper.Crossing.profile_symm, `PHI1Paper.Crossing.raisePair, `PHI1Paper.Crossing.read_unique, `PHI1Paper.Crossing.realize, `PHI1Paper.Crossing.region, `PHI1Paper.Crossing.region_bit, `PHI1Paper.Crossing.region_invariant, `PHI1Paper.Crossing.region_step, `PHI1Paper.Crossing.region_symm, `PHI1Paper.Crossing.regions_split, `PHI1Paper.Crossing.rows, `PHI1Paper.Crossing.rows_length, `PHI1Paper.Crossing.rows_mem, `PHI1Paper.Crossing.rows_unique, `PHI1Paper.Crossing.same_three, `PHI1Paper.Crossing.six_step, `PHI1Paper.Crossing.sizeOfRegion, `PHI1Paper.Crossing.sorted, `PHI1Paper.Crossing.sorted_eq, `PHI1Paper.Crossing.terms, `PHI1Paper.Crossing.valid, `PHI1Paper.Crossing.values, `PHI1Paper.Crossing.values_apply, `PHI1Paper.Crossing.values_assemble]
    true "PHI1Paper.Audits.DeltaCrossing7"
