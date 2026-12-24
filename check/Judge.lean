/- Judge one compiled proof without trusting the file that made it.
   lean --run check/Judge.lean SOL.olean Target target
   SOL.olean must hold a theorem `solution` whose statement is exactly that of `target` in module Target.
   Every constant it adds is replayed in the kernel; only the axioms propext, Classical.choice, Quot.sound are allowed.
   Prints PROVED or NO: REASON. -/
import Lean
open Lean

def allowedAxioms : List Name := [``propext, ``Classical.choice, ``Quot.sound]

def allowedImport (n : Name) : Bool :=
  [`Init, `Std, `Lean, `Mathlib, `Batteries, `Aesop, `Qq, `ProofWidgets, `Plausible, `LeanSearchClient,
   `ImportGraph, `CWBounds].contains n.getRoot

partial def axiomsOf (env : Kernel.Environment) (n : Name) : StateM (NameSet × NameSet) Unit := do
  if (← get).1.contains n then return
  modify fun (s, a) => (s.insert n, a)
  if let some ci := env.find? n then
    if ci matches .axiomInfo _ then modify fun (s, a) => (s, a.insert n)
    for c in ci.getUsedConstantsAsSet do axiomsOf env c

def fail (m : String) : IO UInt32 := do IO.println s!"NO: {m}"; return 1

unsafe def main (args : List String) : IO UInt32 := do
  let [olean, mod, thm] := args | fail "usage: Judge SOL.olean MODULE THEOREM"
  initSearchPath (← findSysroot)
  let (data, _) ← readModuleData olean
  for i in data.imports do
    unless allowedImport i.module do return ← fail s!"imports {i.module}"
  let imports := data.imports.map fun i => { i with importAll := true }
  let env ← importModules (imports.push { module := mod.toName, importAll := true }) {} (loadExts := false)
  let some orig := env.find? thm.toName | fail s!"no theorem {thm} in {mod}"
  let mut new : Std.HashMap Name ConstantInfo := {}
  for n in data.constNames, c in data.constants do
    if env.find? n |>.isSome then return ← fail s!"redefines {n}"
    if n != c.name then return ← fail s!"misnamed constant {n}"
    new := new.insert n c
  let kenv ← try (env.toKernelEnv.replay new) catch e => return ← fail s!"kernel: {e}"
  let some (.thmInfo sol) := kenv.find? `solution | fail "no theorem named solution"
  unless sol.levelParams.length == orig.levelParams.length do return ← fail "different universes"
  let t := orig.type.instantiateLevelParams orig.levelParams (sol.levelParams.map .param)
  let (_, (_, axs)) := (axiomsOf kenv `solution).run ({}, {})
  let bad := axs.toList.filter (!allowedAxioms.contains ·)
  unless bad.isEmpty do return ← fail s!"rests on {bad}"
  if sol.type == t then IO.println s!"PROVED: {thm}"; return 0
  fail s!"`solution` does not state {thm} word for word"
