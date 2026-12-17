module

public meta import Lean.Elab.Command
public meta import Lean.Util.CollectAxioms

public section

open Lean Elab Command

namespace PHI1ACFree.Audits

/-! A precompiled exhaustive auditor. It checks the same actual Lean module
origins, transitive axioms, and fully explicit types as the previous inline
auditor, while avoiding compilation of a large meta-program in a large imported
mathematical environment. This module introduces no mathematical axioms. -/

meta def runAudit (allowed assigned endpoints : Array Name)
    (originTypes : Bool) (label : String) : CommandElabM Unit := do
  let out ← IO.getStdout
  out.putStrLn ("PHI1_AUDIT_ENGINE_STARTED " ++ label)
  out.flush
  let env ← getEnv
  let mut counts : NameMap Nat := {}
  let mut visited : NameSet := {}
  for source in assigned do counts := counts.insert source 0
  -- `finalizeImport` constructs the kernel constant map from these complete
  -- per-module `constNames` arrays. Requiring `importAll` includes private and
  -- generated kernel declarations without scanning every unrelated import.
  for index in [:env.header.moduleData.size] do
    let some source := env.header.moduleNames[index]? | continue
    unless assigned.contains source do continue
    unless env.header.modules[index]!.importAll do
      throwError "Exhaustive audit requires import all for {source}"
    for decl in env.header.moduleData[index]!.constNames do
      unless (env.getModuleIdxFor? decl).map (fun i => i.toNat) == some index do continue
      if visited.contains decl then continue
      visited := visited.insert decl
      let axioms ← Lean.collectAxioms decl
      for axiomName in axioms do
        unless allowed.contains axiomName do
          throwError "Forbidden transitive axiom {axiomName} in {source}: {decl}"
      counts := counts.insert source ((counts.find? source).getD 0 + 1)
      let report := Json.mkObj [
        ("source_module", toJson source.toString),
        ("declaration", toJson decl.toString),
        ("axioms", toJson (axioms.toList.map Name.toString))]
      logInfo m!"ORIGIN_DECLARATION_JSON {report.compress}"
      if originTypes then
        let info ← getConstInfo decl
        logInfo m!"ORIGIN_TYPE_BEGIN {decl}"
        logInfo m!"{info.type}"
        logInfo m!"ORIGIN_TYPE_END {decl}"
  -- The local half of SMap contains exactly the declarations added while
  -- checking the current module. This permits an audit placed at the end of a
  -- mathematical source, without re-importing that source's private artifact.
  let currentSource := env.header.mainModule
  if assigned.contains currentSource then
    for (decl, _) in env.constants.map₂ do
      if (env.getModuleIdxFor? decl).isSome then
        throwError "Unexpected imported origin in current declaration table: {decl}"
      if visited.contains decl then continue
      visited := visited.insert decl
      let axioms ← Lean.collectAxioms decl
      for axiomName in axioms do
        unless allowed.contains axiomName do
          throwError "Forbidden transitive axiom {axiomName} in {currentSource}: {decl}"
      counts := counts.insert currentSource ((counts.find? currentSource).getD 0 + 1)
      let report := Json.mkObj [
        ("source_module", toJson currentSource.toString),
        ("declaration", toJson decl.toString),
        ("axioms", toJson (axioms.toList.map Name.toString))]
      logInfo m!"ORIGIN_DECLARATION_JSON {report.compress}"
      if originTypes then
        let info ← getConstInfo decl
        logInfo m!"ORIGIN_TYPE_BEGIN {decl}"
        logInfo m!"{info.type}"
        logInfo m!"ORIGIN_TYPE_END {decl}"
  for source in assigned do
    unless (counts.find? source).getD 0 > 0 do
      throwError "Assigned source module has no originating declarations: {source}"
    let report := Json.mkObj [
      ("source_module", toJson source.toString),
      ("declaration_count", toJson ((counts.find? source).getD 0))]
    logInfo m!"ORIGIN_MODULE_JSON {report.compress}"
  for decl in endpoints do
    let info ← getConstInfo decl
    let axioms ← Lean.collectAxioms decl
    for axiomName in axioms do
      unless allowed.contains axiomName do
        throwError "Forbidden endpoint axiom {axiomName} in {decl}"
    let report := Json.mkObj [
      ("declaration", toJson decl.toString),
      ("axioms", toJson (axioms.toList.map Name.toString))]
    logInfo m!"ENDPOINT_JSON {report.compress}"
    logInfo m!"ENDPOINT_TYPE_BEGIN {decl}"
    logInfo m!"{info.type}"
    logInfo m!"ENDPOINT_TYPE_END {decl}"
  logInfo m!"PHI1_CONTINUATION_AUDIT_PASSED {label}"

end PHI1ACFree.Audits
