module

import Lean

/- This standalone inspector asks Lean for a full environment. An ordinary
   public module import can omit private constants and hide theorem bodies.
   No proof module imports this file.

   Walk references in types and values directly. This is a separate check
   from Lean.collectAxioms in verification/Direct.lean. -/

open Lean

/-- For each unexpected axiom, follow reverse references back to every
project declaration that uses it, including through cycles. -/
private def reportUsers (owners : NameMap Name) (parents : NameMap (List Name))
    (bad : Name) : IO Unit := do
  let mut visited : NameSet := {}
  let mut todo := #[bad]
  while !todo.isEmpty do
    let n := todo.back!
    todo := todo.pop
    if visited.contains n then continue
    visited := visited.insert n
    if let some m := owners.find? n then
      IO.println s!"CEN|depends|{m}|{n}|{bad}"
    for p in (parents.find? n).getD [] do
      unless visited.contains p do todo := todo.push p

set_option maxHeartbeats 0 in
run_cmd do
  -- The private import level reads all declaration bodies. No persistent
  -- environment extensions or cached axiom lists are loaded.
  let env ← importModules #[{module := `Cerny}] {} (level := .private)
  let names := env.header.moduleNames
  let standard := [``propext, ``Classical.choice, ``Quot.sound]
  let mut owners : NameMap Name := {}
  let mut todo := #[]
  let mut theorems := 0
  for i in [:names.size] do
    let m := names[i]!
    unless (`Cerny).isPrefixOf m do continue
    IO.println s!"CEN|module|{m}"
    for c in env.header.moduleData[i]!.constNames do
      -- A generated congruence lemma can be shared by several modules.
      if owners.contains c then continue
      owners := owners.insert c m
      todo := todo.push c
      let some info := env.checked.get.find? c | throwError "Cannot inspect {c} in {m}"
      if let .axiomInfo _ := info then IO.println s!"CEN|axiom|{m}|{c}"
      if let .thmInfo _ := info then theorems := theorems + 1

  let mut seen : NameSet := {}
  let mut parents : NameMap (List Name) := {}
  let mut axioms : NameSet := {}
  while !todo.isEmpty do
    let n := todo.back!
    todo := todo.pop
    if seen.contains n then continue
    seen := seen.insert n
    let some c := env.checked.get.find? n | throwError "Unresolved dependency {n}"
    if let .axiomInfo _ := c then axioms := axioms.insert n
    for child in c.getUsedConstantsAsSet do
      parents := parents.insert child (n :: (parents.find? child).getD [])
      unless seen.contains child do todo := todo.push child
  for ax in axioms do
    unless standard.contains ax do reportUsers owners parents ax
  IO.println s!"CEN|decls|{owners.size}"
  IO.println s!"CEN|theorems|{theorems}"
  IO.println s!"CEN|closure|{seen.size}"
  IO.println "CEN|complete"
