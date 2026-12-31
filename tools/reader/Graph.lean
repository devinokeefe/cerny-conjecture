module

import Lean

/- Inspect the references in the types and values of all project declarations.
   This file is independent of the proof. The script that reads this output
   uses the edges to build an offline reading aid. -/
open Lean

private def kind : ConstantInfo → String
  | .thmInfo _ => "theorem"
  | .defnInfo _ => "definition"
  | .opaqueInfo _ => "opaque"
  | .inductInfo _ => "inductive"
  | .ctorInfo _ => "constructor"
  | .recInfo _ => "recursor"
  | .axiomInfo _ => "axiom"
  | .quotInfo _ => "quotient"

set_option maxHeartbeats 0 in
run_cmd do
  -- Load private bodies and source ranges, including those in transitive imports.
  let env ← importModules #[{module := `Cerny}] {} (level := .private)
  let names := env.header.moduleNames
  let mut members : NameSet := {}
  for i in [:names.size] do
    unless (`Cerny).isPrefixOf names[i]! do continue
    for c in env.header.moduleData[i]!.constNames do
      members := members.insert c
  for i in [:names.size] do
    let m := names[i]!
    unless (`Cerny).isPrefixOf m do continue
    for c in env.header.moduleData[i]!.constNames do
      let some d := env.checked.get.find? c | throwError "Cannot inspect {c}"
      let used := d.getUsedConstantsAsSet.toList.filter (fun n => members.contains n && n != c)
      let r ← withEnv env do findDeclarationRanges? c
      let start := (r.map (·.selectionRange.pos.line)).getD 0
      let stop := (r.map (·.range.endPos.line)).getD 0
      let row := (toString m, toString c, kind d, start, stop, used.map toString)
      IO.println (toJson row).compress
