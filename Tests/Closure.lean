import CFMP7
import CFMPA
import Review

/- Audit the transitive kernel dependencies of all imported project declarations.
   Share the traversal across roots, including private and generated declarations. -/
set_option maxHeartbeats 0
set_option maxRecDepth 100000
open Lean in
run_cmd do
  let env ← getEnv
  let mut roots := #[]
  let mut mods := 0
  let mut proofs := 0
  for m in env.header.moduleNames, md in env.header.moduleData do
    unless (`CFMP7).isPrefixOf m || (`CFMPA).isPrefixOf m || (`Review).isPrefixOf m do continue
    mods := mods + 1
    IO.println s!"MODULE {m} {md.constants.size}"
    for ci in md.constants do
      if let .thmInfo _ := ci then proofs := proofs + 1
      roots := roots.push ci.name
  let (_, report) := ((roots.forM Lean.CollectAxioms.collect).run env).run {}
  IO.println s!"modules {mods}, constants {roots.size}, theorem constants {proofs}"
  IO.println s!"closure {report.axioms}"
  if roots.isEmpty || report.axioms.isEmpty then throwError "empty audit"
  for a in report.axioms do
    unless [`propext, `Classical.choice, `Quot.sound].contains a do
      throwError "unexpected dependency {a}"
