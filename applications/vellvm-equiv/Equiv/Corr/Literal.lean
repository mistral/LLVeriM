import Equiv.Corr.Defs
import VellvmDriver
import LLVM2Lean.Frontend.LLDef

/-!
# Corpus programs as literals, for the examples of `Corr`

Meta code (it imports `Lean`): it turns a program into a closed term **at elaboration time**, as
LLVM2Lean's `ll_module%` does (`LLVM2Lean/Frontend/LLDef.lean`), so that the kernel evaluates
`corr?` on literals and never runs a front end or `typ_to_dtyp` (whose well-founded recursion the
kernel does not unfold).

* `vellvm_prog% "path.v.ast"`: the program `TopLevel.interpreter` runs on the dump of Vellvm's OCaml
  parser (`data/vellvm-ocaml/…`): `convert_types (mcfg_of_tle (link PREDEFINED_FUNCTIONS
  (link_all [p] [])))` (`Vellvm/Semantics/TopLevel.lean:162,323-331`, `VellvmDriver/Main.lean`).
* `vellvm_ast% "path.v.ast"`: the dump's program itself, before linking (for `CorrP`).
* `ll_file% "path.ll"`: LLVM2Lean's module of an `.ll` file (`Frontend.elaborateText`, the front
  end `llvm2lean-run` uses); `ll_text% "…"` the same on inline text (for mutation tests).

Paths are relative to the package source root.
-/

open Lean Elab Term Meta

namespace Equiv.Corr.Literal

/-- Read a fixture relative to the package source root, even when Lake builds this module
as a dependency of a project in another directory. -/
def readFixture (path : String) : CoreM String := do
  let mut root ← IO.FS.realPath (← getFileName)
  for _ in (← getMainModule).components do
    let some parent := root.parent | throwError "no package root for {root}"
    root := parent
  IO.FS.readFile (root / path)

/-- Vellvm's `Repr` prints a Rocq string as `string.ofString "…"`, which does not re-read as an
argument; write it `(string% "…")` (the same term, `Stdlib/Strings/String.lean`). -/
def fixStrings (s : String) : String := Id.run do
  let parts := s.splitOn "string.ofString \""
  let mut out := parts.head!
  for part in parts.tail! do
    let (lit, rest) := go part.toList []
    out := out ++ "(string% \"" ++ String.ofList lit ++ "\")" ++ String.ofList rest
  return out
where
  /-- Split after the closing quote of a string literal's body. -/
  go : List Char → List Char → List Char × List Char
    | '\\' :: c :: r, acc => go r (c :: '\\' :: acc)
    | '"' :: r, acc => (acc.reverse, r)
    | c :: r, acc => go r (c :: acc)
    | [], acc => (acc.reverse, [])

/-- The program Vellvm's interpreter runs, from a dump of its parser. -/
def vellvmProg (dump : String) : Except String VProg := do
  let p ← VellvmDriver.readAST dump
  pure (Vellvm.Syntax.TypToDtyp.convert_types (Vellvm.Syntax.CFG.mcfg_of_tle
    (Vellvm.Semantics.TopLevel.link Vellvm.Semantics.TopLevel.PREDEFINED_FUNCTIONS
      (Vellvm.Semantics.TopLevel.link_all [p] []))))

/-- `vellvm_prog% "path.v.ast"`: the linked, type-converted program of a Vellvm dump. -/
elab "vellvm_prog% " s:str : term => do
  let dump ← readFixture s.getString
  match vellvmProg dump with
  | .error e => throwError "vellvm_prog%: {e}"
  | .ok p =>
    match Parser.runParserCategory (← getEnv) `term (fixStrings (toString (repr p))) with
    | .error e => throwError "vellvm_prog%: cannot re-read the program: {e}"
    | .ok stx => elabTerm stx (some (← elabType (← `(Equiv.Corr.VProg))))

/-- `vellvm_ast% "path.v.ast"`: the program of a Vellvm dump as its parser returns it, before
linking and `convert_types` (the `p` of `CorrP p m`, `Equiv.Corr.Fragment`). -/
elab "vellvm_ast% " s:str : term => do
  let dump ← readFixture s.getString
  match VellvmDriver.readAST dump with
  | .error e => throwError "vellvm_ast%: {e}"
  | .ok p =>
    match Parser.runParserCategory (← getEnv) `term (fixStrings (toString (repr p))) with
    | .error e => throwError "vellvm_ast%: cannot re-read the program: {e}"
    | .ok stx => elabTerm stx (some (← elabType (← `(VellvmDriver.Program))))

/-- `ll_text% "…"`: LLVM2Lean's module of an `.ll` text. -/
elab "ll_text% " s:str : term => do
  match LLVM2Lean.Frontend.elaborateText s.getString with
  | .error e => throwError "ll_text%: {e}"
  | .ok m => FVM.FrontendKit.elabRepr "ll_text%" "the module" m (mkConst ``LLVM2Lean.IR.Module)

/-- `ll_file% "path.ll"`: LLVM2Lean's module of an `.ll` file. -/
elab "ll_file% " s:str : term => do
  match LLVM2Lean.Frontend.elaborateText (← readFixture s.getString) with
  | .error e => throwError "ll_file%: {e}"
  | .ok m => FVM.FrontendKit.elabRepr "ll_file%" "the module" m (mkConst ``LLVM2Lean.IR.Module)

end Equiv.Corr.Literal
