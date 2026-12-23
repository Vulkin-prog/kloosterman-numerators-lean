module

public import Lean

/-! # Check the statements against the compiled library

Read the Challenge independently, then look up its declarations in an
environment built from the Solution. Check the names, types and definitions,
including the fields and constructors of the structures. Only the proofs
selected for comparison are deliberately different. The separate Comparator
and kernel replays provide the external checks.
-/

open Lean

private def parts (mod : Name) : IO (Array ModuleData) := do
  let f ← findOLean mod
  let entries ← readModuleDataParts
    #[f, OLeanLevel.server.adjustFileName f, OLeanLevel.private.adjustFileName f]
  return entries.map Prod.fst

private def check (tag : String) (data : ModuleData) (env : Environment)
    (targets : Array Name) : IO Unit := do
  let mut errors := #[]
  for x in data.constants do
    let some y := env.checked.get.find? x.name
      | errors := errors.push s!"missing {x.name}"
        continue
    if x.levelParams != y.levelParams || x.type != y.type then
      errors := errors.push s!"type of {x.name}"
    if targets.contains x.name then continue
    let same : Bool := match x, y with
      | .defnInfo p, .defnInfo q => p.value == q.value
      | .thmInfo p, .thmInfo q => p.value == q.value
      | .inductInfo p, .inductInfo q => p.numParams == q.numParams && p.ctors == q.ctors
      | .ctorInfo p, .ctorInfo q => p.induct == q.induct && p.cidx == q.cidx
      | .recInfo p, .recInfo q => p.all == q.all &&
          p.rules.map (·.rhs) == q.rules.map (·.rhs)
      | .axiomInfo _, .axiomInfo _ => true
      | _, _ => false
    unless same do errors := errors.push s!"value of {x.name}"
  unless errors.isEmpty do
    throw <| IO.userError s!"{tag} differences: {errors}"
  for n in targets do
    unless data.constNames.contains n do
      throw <| IO.userError s!"{tag} unused target {n}"
  IO.println s!"{tag} checked {data.constants.size} constants and {targets.size} statements"

public def main : IO Unit := do
  initSearchPath (← findSysroot)
  let cfg ← IO.ofExcept <| Json.parse (← IO.FS.readFile "comparator.json")
  let targets : Array String ← IO.ofExcept <| cfg.getObjValAs? (Array String) "theorem_names"
  let a ← parts `NumeratorsChallenge
  let env ← importModules (loadExts := false) #[{ module := `NumeratorsSolution }] {}
  let exported ← importModules (level := .exported) (loadExts := false) #[{ module := `NumeratorsSolution }] {}
  check "Public" a[0]! exported (targets.map String.toName)
  check "Full" a[2]! env (targets.map String.toName)
