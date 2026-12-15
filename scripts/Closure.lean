import CVQKD
import Lean

/-! Inspect the complete type/body dependency closure of every safe project
declaration. Compiler runtime helpers are inventoried separately; none may
occur in a mathematical dependency closure. Uses a list as the pending
stack so that adding the dependencies of one declaration costs only
the size of that dependency list. This is inspection tooling. -/
open Lean Elab Command
set_option maxHeartbeats 100000000 in
run_cmd do
  let env := (← getEnv).setExporting false
  let mut roots : Array Name := #[]
  let mut runtime : Array Name := #[]
  for (name, ci) in env.constants do
    if let some idx := env.getModuleIdxFor? name then
      if (`CVQKD).isPrefixOf env.header.moduleNames[idx]! then
        if ci.isUnsafe || ci.isPartial then
          runtime := runtime.push name
        else
          roots := roots.push name
  for name in runtime.qsort Name.lt do
    let some base := Compiler.isUnsafeRecName? name |
      throwError "Unclassified unsafe/partial project declaration: {name}"
    let some ci := env.find? base | throwError "Missing safe origin for runtime helper: {name}"
    if ci.isUnsafe || ci.isPartial then throwError "Runtime helper origin is not safe: {base}"
    logInfo s!"COMPILER_RUNTIME_HELPER\t{name}\t{base}"
  let mut pending := roots.toList
  let mut visited : NameSet := {}
  while !pending.isEmpty do
    let name := pending.head!
    pending := pending.tail
    unless visited.contains name do
      visited := visited.insert name
      let some ci := env.find? name | throwError "Missing logical dependency: {name}"
      if ci.isUnsafe || ci.isPartial then
        throwError "Unsafe/partial declaration in project logical closure: {name}"
      pending := ci.type.getUsedConstants.toList ++ pending
      if let some value := ci.value? (allowOpaque := true) then
        pending := value.getUsedConstants.toList ++ pending
      if let .inductInfo info := ci then
        pending := info.ctors ++ pending
  logInfo s!"PROJECT_SAFETY_PASSED\t{roots.size}\t{runtime.size}\t{visited.size}"
