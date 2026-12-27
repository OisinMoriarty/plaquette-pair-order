import BrRoot
import Trivial
/-! Axiom report. The build FAILS here if any constant of the project (all modules `FH.*` and the audit files) uses an axiom other than
`propext`, `Classical.choice`, `Quot.sound`, or if any module declares an axiom. Unsafe, partial and opaque constants are counted and named. -/
open Lean Elab Command
run_cmd do
  let env ← getEnv
  let ok := [``propext, ``Classical.choice, ``Quot.sound]
  let audit := [`ROOT, `BrTorus, `BrGround, `BrRoot, `Disconnected, `Trivial]
  let mut st : CollectAxioms.State := {}
  let mut nc := 0; let mut nt := 0; let mut decl : Array Name := #[]; let mut odd : Array Name := #[]; let mut mods := 0
  for i in [0:env.header.moduleNames.size] do
    let m := env.header.moduleNames[i]!
    if m.getRoot != `FH && !audit.contains m then continue
    mods := mods + 1
    for c in env.header.moduleData[i]!.constNames do
      let some ci := env.find? c | throwError "missing {c}"
      nc := nc + 1
      match ci with
      | .axiomInfo _ => decl := decl.push c
      | .opaqueInfo _ => odd := odd.push c
      | .thmInfo _ => nt := nt + 1
      | _ => pure ()
      if ci.isUnsafe || ci.isPartial then odd := odd.push c
      st := (((CollectAxioms.collect c).run env).run st).2
  let bad := st.axioms.filter fun a => !ok.contains a
  logInfo m!"{mods} modules, {nc} constants, {nt} theorems"
  logInfo m!"axioms declared in the project: {decl}"
  logInfo m!"axioms used anywhere in the project: {st.axioms}"
  logInfo m!"unsafe, partial or opaque constants: {odd.size}, of which not compiler helpers `_unsafe_rec`: {odd.filter fun n => !(n.toString.endsWith "_unsafe_rec")}"
  unless bad.isEmpty && decl.isEmpty do throwError "NOT ALLOWED: {bad} {decl}"
#print axioms FH.Main.final
#print axioms Bridge.ROOT_holds
#print axioms Audit.disconnected_false
#print axioms Audit.not_vacuous
