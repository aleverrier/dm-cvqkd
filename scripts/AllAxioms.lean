import CVQKD
import Lean

/-! Ordinary actual #print axioms for every declaration owned by a project
module, including helpers whose names contain private numeric components. -/
open Lean Elab Command
set_option maxHeartbeats 1000000000 in
run_cmd do
  let env := (← getEnv).setExporting false
  for mod in env.header.moduleNames do
    if (`CVQKD).isPrefixOf mod then logInfo s!"MODULE\t{mod}"
  let mut names : Array Name := #[]
  for (name, _) in env.constants do
    if let some idx := env.getModuleIdxFor? name then
      if (`CVQKD).isPrefixOf env.header.moduleNames[idx]! then
        names := names.push name
  for name in names.qsort (fun a b => a.toString < b.toString) do
    elabCommand (← `(command| #print axioms $(mkCIdent name)))
  logInfo s!"DECLARATIONS\t{names.size}"
