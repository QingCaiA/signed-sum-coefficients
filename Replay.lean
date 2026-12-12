import Lean
import Lean.Replay

/-!
Recheck project declarations against a fresh environment of external imports only.
The project modules are read as data. They are never trusted as base imports.
-/
open Lean

def allowed : List Name := [`propext, `Classical.choice, `Quot.sound]

def main (args : List String) : IO Unit := do
  initSearchPath (← findSysroot)
  let (root, _) ← readModuleData (← findOLean `Signed)
  let names := (`Signed :: (root.imports.map (·.module)).toList.filter (fun m => m.getRoot == `Signed))
  unless args.isEmpty do throw <| IO.userError "use without arguments"
  if names.isEmpty then throw <| IO.userError "no modules supplied"
  let mut external : Array Import := #[]
  let mut decls : Std.HashMap Name ConstantInfo := {}
  let mut modules : Array (Name × Array Name) := #[]
  let mut nThm := 0
  for name in names do
    unless name.getRoot == `Signed do throw <| IO.userError s!"unexpected module {name}"
    let (data, _) ← readModuleData (← findOLean name)
    for imp in data.imports do
      if imp.module.getRoot == `Signed then
        unless names.contains imp.module do
          throw <| IO.userError s!"missing project dependency {imp.module}"
      else if !(external.any (·.module == imp.module)) then
        external := external.push imp
    let mut here : Array Name := #[]
    for ci in data.constants do
      if ci.isUnsafe || ci.isPartial then
        throw <| IO.userError s!"nonlogical declaration {ci.name}"
      if let .axiomInfo _ := ci then throw <| IO.userError s!"project axiom {ci.name}"
      if let .thmInfo _ := ci then nThm := nThm + 1
      -- Separate modules sometimes generate the same equation lemma on demand.
      -- Require matching statements, then check each proof under a fresh name.
      let mut entry := ci
      if let some previous := decls[ci.name]? then
        match previous, ci with
        | .thmInfo a, .thmInfo b =>
          unless a.type == b.type && a.levelParams == b.levelParams && a.all == b.all do
            throw <| IO.userError s!"unequal theorem statements {ci.name}"
          let newName := Name.str ci.name s!"replayCopy{decls.size}"
          entry := .thmInfo { b with name := newName, all := [newName] }
        | _, _ => throw <| IO.userError s!"unexpected duplicate {ci.name}"
      if decls.contains entry.name then throw <| IO.userError s!"name collision {entry.name}"
      here := here.push entry.name
      decls := decls.insert entry.name entry
    modules := modules.push (name, here)
  if nThm == 0 then throw <| IO.userError "no theorems supplied"
  let base ← importModules external {} 0
  for name in base.header.moduleNames do
    if name.getRoot == `Signed then throw <| IO.userError s!"contaminated base {name}"
  for (name, _) in decls.toList do
    if base.contains name then throw <| IO.userError s!"already in base {name}"
  IO.println s!"Lean {Lean.versionString} | {modules.size} modules | {decls.size} declarations | {nThm} theorem entries"
  let checked ← Lean.Environment.replay decls base
  for (name, ns) in modules do
    let mut state : CollectAxioms.State := {}
    for nm in ns do
      unless checked.contains nm do throw <| IO.userError s!"missing checked constant {nm}"
      state := ((CollectAxioms.collect nm).run checked).run state |>.2
    let axs := state.axioms.toList.mergeSort (fun a b => a.toString ≤ b.toString)
    for ax in axs do
      unless allowed.contains ax do throw <| IO.userError s!"unexpected dependency {name} -> {ax}"
    IO.println s!"PASS {name} | {ns.size} declarations | axioms {axs}"
  IO.println "PASS kernel replay and transitive axiom audit"
