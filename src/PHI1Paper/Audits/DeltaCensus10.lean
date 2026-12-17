module

import all PHI1Paper.CensusAll4
import all PHI1Paper.CensusAll5
import all PHI1Paper.CensusChunks
import all PHI1Paper.CensusCodes
import all PHI1Paper.CensusConjugacy
import all PHI1Paper.CensusDescent
import all PHI1Paper.CensusGroups
import all PHI1Paper.CensusList4
import all PHI1Paper.CensusList5
import all PHI1Paper.CensusOrbit4
import all PHI1Paper.CensusOrbit5
import all PHI1Paper.CensusTable4
import all PHI1Paper.CensusTable5
meta import PHI1ACFree.Audits.Engine

set_option maxHeartbeats 3000000 in
set_option pp.explicit true in
set_option pp.universes true in
set_option pp.fullNames true in
run_cmd do
  PHI1ACFree.Audits.runAudit
    #[`propext, `Quot.sound]
    #[`PHI1Paper.CensusAll4, `PHI1Paper.CensusAll5, `PHI1Paper.CensusChunks, `PHI1Paper.CensusCodes, `PHI1Paper.CensusConjugacy, `PHI1Paper.CensusDescent, `PHI1Paper.CensusGroups, `PHI1Paper.CensusList4, `PHI1Paper.CensusList5, `PHI1Paper.CensusOrbit4, `PHI1Paper.CensusOrbit5, `PHI1Paper.CensusTable4, `PHI1Paper.CensusTable5]
    #[`PHI1Paper.All4.codes, `PHI1Paper.All4.extended, `PHI1Paper.All4.offsets, `PHI1Paper.All4.steps, `PHI1Paper.All4.subgroups, `PHI1Paper.All5.codes, `PHI1Paper.All5.extended, `PHI1Paper.All5.offsets, `PHI1Paper.All5.steps, `PHI1Paper.All5.subgroups, `PHI1Paper.Census.Catalog, `PHI1Paper.Census.Catalog.exhaustive, `PHI1Paper.Census.Catalog.group, `PHI1Paper.Census.Catalog.inj, `PHI1Paper.Census.Catalog.member, `PHI1Paper.Census.Checked, `PHI1Paper.Census.Checked.chosen, `PHI1Paper.Census.Checked.classes, `PHI1Paper.Census.Checked.reaches, `PHI1Paper.Census.Checked.separates, `PHI1Paper.Census.Checked.transports, `PHI1Paper.Census.Conjugate, `PHI1Paper.Census.Data, `PHI1Paper.Census.Held, `PHI1Paper.Census.Held.put_bit, `PHI1Paper.Census.Held.run, `PHI1Paper.Census.Held.step, `PHI1Paper.Census.Leaf, `PHI1Paper.Census.MaximalIndex, `PHI1Paper.Census.Model, `PHI1Paper.Census.Orbits, `PHI1Paper.Census.Row, `PHI1Paper.Census.Row.bit, `PHI1Paper.Census.Row.divide, `PHI1Paper.Census.Row.group, `PHI1Paper.Census.Row.inv, `PHI1Paper.Census.Row.unique, `PHI1Paper.Census.allRows, `PHI1Paper.Census.at_images, `PHI1Paper.Census.at_scan, `PHI1Paper.Census.byte, `PHI1Paper.Census.carries, `PHI1Paper.Census.carries_comp, `PHI1Paper.Census.carries_inverse, `PHI1Paper.Census.carries_unique, `PHI1Paper.Census.catalog_ok, `PHI1Paper.Census.check, `PHI1Paper.Census.checked, `PHI1Paper.Census.closedRow, `PHI1Paper.Census.conjug, `PHI1Paper.Census.conjug_rule, `PHI1Paper.Census.contradiction_step, `PHI1Paper.Census.derive, `PHI1Paper.Census.encode, `PHI1Paper.Census.images, `PHI1Paper.Census.leafModel, `PHI1Paper.Census.maximal, `PHI1Paper.Census.mem_code, `PHI1Paper.Census.orbitTest, `PHI1Paper.Census.orbits_ok, `PHI1Paper.Census.owns, `PHI1Paper.Census.perm, `PHI1Paper.Census.perm_at, `PHI1Paper.Census.put, `PHI1Paper.Census.row_ok, `PHI1Paper.Census.run, `PHI1Paper.Census.scan, `PHI1Paper.Census.scan_add, `PHI1Paper.Census.stepTest, `PHI1Paper.Census.tab, `PHI1Paper.Census.testExtensions, `PHI1Paper.Census.verifyRow, `PHI1Paper.List4.catalog, `PHI1Paper.List4.data, `PHI1Paper.List4.items, `PHI1Paper.List4.masks, `PHI1Paper.List4.rows_checked, `PHI1Paper.List5.catalog, `PHI1Paper.List5.data, `PHI1Paper.List5.items, `PHI1Paper.List5.masks, `PHI1Paper.List5.rows_checked, `PHI1Paper.Orbit4.actionRows, `PHI1Paper.Orbit4.census, `PHI1Paper.Orbit4.classes, `PHI1Paper.Orbit4.orbits, `PHI1Paper.Orbit4.orbits_checked, `PHI1Paper.Orbit5.actionRows, `PHI1Paper.Orbit5.census, `PHI1Paper.Orbit5.classes, `PHI1Paper.Orbit5.covered, `PHI1Paper.Orbit5.orbits, `PHI1Paper.Orbit5.orbits_checked, `PHI1Paper.Orbit5.part, `PHI1Paper.Table4.action, `PHI1Paper.Table4.cols, `PHI1Paper.Table4.id_perm, `PHI1Paper.Table4.model, `PHI1Paper.Table4.products, `PHI1Paper.Table4.rows, `PHI1Paper.Table5.action, `PHI1Paper.Table5.cols, `PHI1Paper.Table5.id_perm, `PHI1Paper.Table5.model, `PHI1Paper.Table5.products, `PHI1Paper.Table5.rows]
    true "PHI1Paper.Audits.DeltaCensus10"
