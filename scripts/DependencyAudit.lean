module

public import Lean

/-! # Follow the dependencies of all 29 results

Traverse the graph of declarations from the proved theorems using Lean's
getUsedConstantsAsSet on each type and value. This includes proofs and opaque
values. There is no cutoff at project or library boundaries. Count the modules
reached, check the axiom set and report involvement of the earlier libraries.
-/

open Lean

private def src (env : Environment) (n : Name) : Name := Id.run do
  let some i := env.getModuleIdxFor? n | return .anonymous
  return env.header.moduleNames[i.toNat]!

public def main : IO Unit := do
  initSearchPath (← findSysroot)
  let cfg ← IO.ofExcept <| Json.parse (← IO.FS.readFile "comparator.json")
  let targets : Array String ← IO.ofExcept <| cfg.getObjValAs? (Array String) "theorem_names"
  let env ← importModules (loadExts := false) #[{ module := `NumeratorsSolution }] {}
  let mut seen : Std.HashSet Name := {}
  let mut queue := targets.map String.toName
  let mut modules : NameSet := {}
  let mut families : Std.HashMap String Nat := {}
  let mut axioms : NameSet := {}
  let mut pos := 0
  for root in queue do seen := seen.insert root
  while pos < queue.size do
    let n := queue[pos]!
    pos := pos + 1
    let some ci := env.checked.get.find? n
      | throw <| IO.userError s!"Missing constant {n}"
    let m := src env n
    modules := modules.insert m
    let family := (m.toString.splitOn ".").head!
    families := families.insert family (families.getD family 0 + 1)
    if let .axiomInfo _ := ci then axioms := axioms.insert n
    for child in ci.getUsedConstantsAsSet do
      if !seen.contains child then
        seen := seen.insert child
        queue := queue.push child
  let axs := (axioms.toArray.qsort Name.lt).map Name.toString
  unless axs.size == 3 && axs.all (fun n => #["propext", "Classical.choice", "Quot.sound"].contains n) do
    throw <| IO.userError s!"Unexpected axioms {axs}"
  if seen.contains `New.grh || seen.contains `sorryAx || seen.contains `Lean.ofReduceBool then
    throw <| IO.userError "Unexpected dependency"
  IO.println (Json.mkObj [
    ("targets",toJson targets.size), ("declarations",toJson seen.size),
    ("module_count",toJson modules.toArray.size), ("axioms",toJson axs),
    ("declarations_by_source",Json.mkObj (families.toList.map fun (k,n) => (k,toJson n))),
    ("prime_variance_modules",toJson (((modules.toArray.filter (`PrimeVariance).isPrefixOf).qsort
      Name.lt).map Name.toString)),
    ("New.grh",toJson (seen.contains `New.grh)), ("sorryAx",toJson (seen.contains `sorryAx))]).pretty
