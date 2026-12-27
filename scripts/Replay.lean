/-
Adapted from Lean/Replay.lean of Lean 4.24.0:
Copyright (c) 2023 Kim Morrison. All rights reserved.
Released under Apache 2.0 license as described in the file licenses/Apache-2.0.txt.
Authors: Kim Morrison
-/
/- Kernel replay in slices, on the KERNEL environment (code of Lean/Replay.lean, Lean 4.24, with `Kernel.Environment` for `Environment`).
`scripts/order.txt`: all FH modules in dependency order (written by `scripts/replay.sh`). Slice [i,j): import the modules before i and all external imports, then send every
constant of the modules i..j-1 through the kernel. Every constant of every module lies in exactly one slice.
Lean generates some helper lemmas (equations, matchers) identically in several modules. A second copy is compared with the first: same
type required; if the value differs too, a theorem is checked again under a fresh name and a definition is an error. -/
import Lean.Replay
import Lean.Util.Path
open Lean
namespace Lean.Environment
namespace KReplay

structure Context where
  newConstants : Std.HashMap Name ConstantInfo

structure State where
  env : Kernel.Environment
  remaining : NameSet := {}
  pending : NameSet := {}
  postponedConstructors : NameSet := {}
  postponedRecursors : NameSet := {}

abbrev M := ReaderT Context <| StateRefT State IO

/-- Check if a `Name` still needs processing. If so, move it from `remaining` to `pending`. -/
def isTodo (name : Name) : M Bool := do
  let r := (← get).remaining
  if r.contains name then
    modify fun s => { s with remaining := s.remaining.erase name, pending := s.pending.insert name }
    return true
  else
    return false

/-- Use the current `Environment` to throw a `Kernel.Exception`. -/
def throwKernelException (ex : Kernel.Exception) : M Unit := do
  throw <| .userError <| (← ex.toMessageData {} |>.toString)

/-- Add a declaration, possibly throwing a `Kernel.Exception`. -/
def addDecl (d : Declaration) : M Unit := do
  match (← get).env.addDeclCore 0 d (cancelTk? := none) with
  | .ok env => modify fun s => { s with env := env }
  | .error ex => throwKernelException ex

mutual
/--
Check if a `Name` still needs to be processed (i.e. is in `remaining`).

If so, recursively replay any constants it refers to,
to ensure we add declarations in the right order.

The construct the `Declaration` from its stored `ConstantInfo`,
and add it to the environment.
-/
partial def replayConstant (name : Name) : M Unit := do
  if ← isTodo name then
    let some ci := (← read).newConstants[name]? | unreachable!
    replayConstants ci.getUsedConstantsAsSet
    -- Check that this name is still pending: a mutual block may have taken care of it.
    if (← get).pending.contains name then
      match ci with
      | .defnInfo   info =>
        addDecl (Declaration.defnDecl   info)
      | .thmInfo    info =>
        addDecl (Declaration.thmDecl    info)
      | .axiomInfo  info =>
        addDecl (Declaration.axiomDecl  info)
      | .opaqueInfo info =>
        addDecl (Declaration.opaqueDecl info)
      | .inductInfo info =>
        let lparams := info.levelParams
        let nparams := info.numParams
        let all ← info.all.mapM fun n => do pure <| ((← read).newConstants[n]!)
        for o in all do
          modify fun s =>
            { s with remaining := s.remaining.erase o.name, pending := s.pending.erase o.name }
        let ctorInfo ← all.mapM fun ci => do
          pure (ci, ← ci.inductiveVal!.ctors.mapM fun n => do
            pure ((← read).newConstants[n]!))
        -- Make sure we are really finished with the constructors.
        for (_, ctors) in ctorInfo do
          for ctor in ctors do
            replayConstants ctor.getUsedConstantsAsSet
        let types : List InductiveType := ctorInfo.map fun ⟨ci, ctors⟩ =>
          { name := ci.name
            type := ci.type
            ctors := ctors.map fun ci => { name := ci.name, type := ci.type } }
        addDecl (Declaration.inductDecl lparams nparams types false)
      -- We postpone checking constructors,
      -- and at the end make sure they are identical
      -- to the constructors generated when we replay the inductives.
      | .ctorInfo info =>
        modify fun s => { s with postponedConstructors := s.postponedConstructors.insert info.name }
      -- Similarly we postpone checking recursors.
      | .recInfo info =>
        modify fun s => { s with postponedRecursors := s.postponedRecursors.insert info.name }
      | .quotInfo _ =>
        addDecl (Declaration.quotDecl)
      modify fun s => { s with pending := s.pending.erase name }

/-- Replay a set of constants one at a time. -/
partial def replayConstants (names : NameSet) : M Unit := do
  for n in names do replayConstant n

end

/--
Check that all postponed constructors are identical to those generated
when we replayed the inductives.
-/
def checkPostponedConstructors : M Unit := do
  for ctor in (← get).postponedConstructors do
    match (← get).env.find? ctor, (← read).newConstants[ctor]? with
    | some (.ctorInfo info), some (.ctorInfo info') =>
      if ! (info == info') then throw <| IO.userError s!"Invalid constructor {ctor}"
    | _, _ => throw <| IO.userError s!"No such constructor {ctor}"

/--
Check that all postponed recursors are identical to those generated
when we replayed the inductives.
-/
def checkPostponedRecursors : M Unit := do
  for ctor in (← get).postponedRecursors do
    match (← get).env.find? ctor, (← read).newConstants[ctor]? with
    | some (.recInfo info), some (.recInfo info') =>
      if ! (info == info') then throw <| IO.userError s!"Invalid recursor {ctor}"
    | _, _ => throw <| IO.userError s!"No such recursor {ctor}"

end KReplay

open KReplay


def kreplay (new : Std.HashMap Name ConstantInfo) (env : Kernel.Environment) : IO Kernel.Environment := do
  let mut remaining : NameSet := {}
  for (n, ci) in new.toList do if !ci.isUnsafe && !ci.isPartial then remaining := remaining.insert n
  let (_, s) ← StateRefT'.run (s := { env, remaining }) do
    ReaderT.run (r := { newConstants := new }) do
      for n in remaining do replayConstant n
      checkPostponedConstructors
      checkPostponedRecursors
  return s.env
end Lean.Environment

unsafe def main (args : List String) : IO UInt32 := do
  initSearchPath (← findSysroot) -- LEAN_PATH is set by `lake env`
  let i := args[0]!.toNat!; let j := args[1]!.toNat!
  let ms := ((← IO.FS.lines "scripts/order.txt").filter (· ≠ "")).map String.toName
  let slice := ms.extract i j
  let inS : NameSet := slice.foldl (fun s m => s.insert m) {}
  let mut imps : Array Import := (ms.extract 0 i).map fun m => { module := m }
  let mut all : Array (Name × ConstantInfo) := #[]
  for m in slice do
    let (mod, _) ← readModuleData (← findOLean m)
    for im in mod.imports do unless inS.contains im.module do imps := imps.push { module := im.module }
    for n in mod.constNames, c in mod.constants do all := all.push (n, c)
  let env ← importModules imps {} 0
  for m in slice do if env.header.moduleNames.contains m then throw <| IO.userError s!"slice module {m} already imported"
  let k0 := env.toKernelEnv
  let mut new : Std.HashMap Name ConstantInfo := {}
  let mut same := 0; let mut again := 0; let mut skip := 0; let mut extra : Array Declaration := #[]
  for (n, c) in all do
    if c.isUnsafe || c.isPartial then skip := skip + 1
    match new[n]?.or (k0.find? n) with
    | none => new := new.insert n c
    | some o =>
      if o.type != c.type || o.levelParams != c.levelParams then throw <| IO.userError s!"copies of {n} differ in type"
      if o.value? (allowOpaque := true) == c.value? (allowOpaque := true) then same := same + 1
      else match c with
        | .thmInfo t => extra := extra.push (.thmDecl { t with name := n ++ `copy ++ .mkSimple (toString again), all := [n ++ `copy ++ .mkSimple (toString again)] }); again := again + 1
        | _ => throw <| IO.userError s!"copies of {n} differ in value"
  let mut k ← Lean.Environment.kreplay new k0
  for d in extra do
    match k.addDeclCore 0 d none with
    | .ok k' => k := k'
    | .error e => throw <| IO.userError (← (e.toMessageData {}).toString)
  let mut miss := 0
  for (n, c) in new.toList do if !c.isUnsafe && !c.isPartial && (k.find? n).isNone then miss := miss + 1
  IO.println s!"ok {i} {j} constants {all.size} checked {new.size - skip} identical-copies {same} copies-rechecked {again} unsafe-helpers {skip} missing {miss}"
  return 0
