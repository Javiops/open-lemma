import Lean
import Lean.Util.FoldConsts

open Lean

private def names (e : Expr) := (e.getUsedConstants.map Name.toString).qsort (· < ·)

private partial def binderDomains : Expr → Array (Array String)
  | .forallE _ dom body _ => #[names dom] ++ binderDomains body
  | _ => #[]

-- Export theorem types and body-derived labels separately for the masked experiment.
def main (args : List String) : IO Unit := do
  let [modText] := args | throw <| IO.userError "Expected a compiled Lean module name"
  let some mod := Syntax.decodeNameLit ("`" ++ modText) | throw <| IO.userError "Invalid module name"
  initSearchPath (← findSysroot)
  let env ← importModules #[{module := mod, importAll := true}] {}
  let rows := env.constants.fold (init := #[]) fun acc name info => Id.run do
    let some idx := env.getModuleIdxFor? name | return acc
    if env.header.moduleNames[idx.toNat]! != mod then return acc
    let .thmInfo thm := info | return acc
    return acc.push <| Json.mkObj [("name",toJson name.toString),("kind",toJson "theorem"),
      ("typeRefs",toJson (names thm.type)), ("hypotheses",toJson (binderDomains thm.type)),
      ("valueRefs",toJson (names thm.value))]
  IO.println <| (Json.mkObj [("toolchain",toJson Lean.versionString),("scope",toJson modText),
    ("declarations",toJson rows)]).compress
