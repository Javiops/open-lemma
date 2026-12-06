import Lean
import Lean.Util.FoldConsts

open Lean

private def parseName (raw : String) : IO Name := do
  let some name := Syntax.decodeNameLit ("`" ++ raw)
    | throw <| IO.userError s!"Invalid Lean name: {raw}"
  return name

private def sortedNames (e : Expr) : Array String :=
  (e.getUsedConstants.map Name.toString).qsort (· < ·)

-- Inspect the compiled environment with extensions disabled. The input is a module
-- already on the operator's Lean search path, and the subject must belong to it.
def main (args : List String) : IO Unit := do
  let [modText, declText] := args
    | throw <| IO.userError "Expected a compiled module and a fully qualified declaration"
  initSearchPath (← findSysroot)
  let mod ← parseName modText
  let decl ← parseName declText
  let env ← importModules #[{ module := mod, importAll := true }] {}
  let some info := env.find? decl
    | throw <| IO.userError s!"Unknown declaration: {decl}"
  let some idx := env.getModuleIdxFor? decl
    | throw <| IO.userError s!"Unknown defining module for {decl}"
  unless env.header.moduleNames[idx.toNat]! == mod do
    throw <| IO.userError s!"{decl} is declared in {env.header.moduleNames[idx.toNat]!}, not {mod}"
  let value := info.value? (allowOpaque := true)
  let path ← findOLean mod
  IO.println <| (Json.mkObj [
    ("module", toJson modText), ("declaration", toJson declText),
    ("oleanPath", toJson path.toString), ("toolchain", toJson Lean.versionString),
    ("typeRefs", toJson (sortedNames info.type)),
    ("valueRefs", toJson (value.map sortedNames))]).compress
