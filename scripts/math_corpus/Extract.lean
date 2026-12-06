import Lean
import Lean.Util.FoldConsts
open Lean

private def names (e : Expr) : Array String :=
  (e.getUsedConstants.map Name.toString).qsort (· < ·)

private def moduleOf (env : Environment) (n : Name) : Option String := do
  let idx ← env.getModuleIdxFor? n
  return env.header.moduleNames[idx.toNat]!.toString

private def kind : ConstantInfo → String
  | .axiomInfo _ => "axiom"
  | .defnInfo _ => "definition"
  | .thmInfo _ => "theorem"
  | .opaqueInfo _ => "opaque"
  | .quotInfo _ => "quotient"
  | .inductInfo _ => "inductive"
  | .ctorInfo _ => "constructor"
  | .recInfo _ => "recursor"

-- Same import and constant-fold semantics as ../MatchingRefs.lean, batched by defining module.
-- No imported initializers or environment extensions are executed.
def main (args : List String) : IO Unit := do
  let [modText] := args | throw <| IO.userError "Expected module name"
  let some mod := Syntax.decodeNameLit ("`" ++ modText)
    | throw <| IO.userError "Invalid module name"
  initSearchPath (← findSysroot)
  let env ← importModules #[{ module := mod, importAll := true }] {}
  let cs := env.constants.toList.filter (fun (n, _) => moduleOf env n == some modText)
  let cs := cs.toArray.qsort (fun a b => a.1.toString < b.1.toString)
  for (n, info) in cs do
    let value := info.value? (allowOpaque := true)
    let t := names info.type
    let v := value.map names
    let all := (info.type.getUsedConstants ++ (value.map Expr.getUsedConstants).getD #[])
    let all := (all.toList.eraseDups.toArray).qsort (fun a b => a.toString < b.toString)
    let refs := all.map fun r => Json.mkObj [
      ("name", toJson r.toString), ("module", toJson (moduleOf env r)),
      ("positions", toJson ((if t.contains r.toString then #["type"] else #[]) ++
        (if (v.getD #[]).contains r.toString then #["value"] else #[])))]
    let statement ← (Meta.MetaM.run' do return (← Meta.ppExpr info.type).pretty).toIO'
      { fileName := "<corpus>", fileMap := default, options := ({} : Options).setBool `pp.fullNames true }
      { env := env }
    IO.println <| (Json.mkObj [
      ("name", toJson n.toString), ("module", toJson modText),
      ("kind", toJson (kind info)), ("statement", toJson statement),
      ("statementExpr", toJson (toString info.type)),
      ("typeRefs", toJson t), ("valueRefs", toJson v),
      ("bodyStatus", toJson (if value.isSome then "available" else if kind info == "axiom" then "axiom" else "no_value")),
      ("references", toJson refs)]).compress
