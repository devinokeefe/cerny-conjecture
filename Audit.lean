import Lean
import Cerny

/- This module is an inspection tool. No mathematical module imports it. -/
open Lean

set_option maxHeartbeats 0 in
run_cmd do
  let env ← getEnv
  let names := env.header.moduleNames
  let standard := [``propext, ``Classical.choice, ``Quot.sound]
  for i in [:names.size] do
    let m := names[i]!
    unless (`Cerny).isPrefixOf m do continue
    let md := env.header.moduleData[i]!
    IO.println s!"CEN|module|{m}"
    for c in md.constNames do
      let some info := env.find? c | throwError "Cannot inspect {c} in {m}"
      if let .axiomInfo _ := info then
        IO.println s!"CEN|axiom|{m}|{c}"
      let deps ← collectAxioms c
      let extra := deps.filter (fun n => !standard.contains n)
      if !extra.isEmpty then
        IO.println s!"CEN|depends|{m}|{c}|{String.intercalate "," (extra.toList.map toString)}"
      if let .thmInfo _ := info then
        IO.println s!"CEN|theorem|{m}|{c}"
  IO.println "CEN|complete"
