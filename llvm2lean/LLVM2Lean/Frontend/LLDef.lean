import FVM.Libraries.FrontendKit.Literal
import LLVM2Lean.Frontend.Elab
import LLVM2Lean.Frontend.ToExpr
import LLVM2Lean.Frontend.Verified
import LLVM2Lean.IR.Syntax.Wf

/-!
# Real `.ll` text as a module literal (`ll_def`, `ll_def_file`, `ll_module%`, `ll_module_file%`)

For proofs about concrete programs, by tests and by users (`LLVM2Lean/Tests/Bench/`).
`ll_def name "…"`, `ll_def_file name "path"`, `ll_module% "…"`, and `ll_module_file% "path"` parse
and elaborate LLVM text with the package's front end in its proof mode (`llOptions`: the text must
state the x86-64 Linux target) **at elaboration time**, check it with `Module.wf`, and emit the
`IR.Module` and `IR.AATable` directly as closed kernel `Expr`s via `Lean.ToExpr`
(`Frontend/ToExpr.lean`). `ll_def_file` and `ll_module_file%` read the `.ll` file directly without
embedding its text as a Lean string literal, and an optional `(digest := "…")` checks the
`Frontend.verifiedDigest` of the parsed module before elaborating it. A proof then reduces lookups
in the module by evaluation of a literal, never by running the parser in the kernel. The term is
the front end's own output, so the program the theorem is about is the one the interpreter runs.
-/

open Lean Elab Term Meta

namespace LLVM2Lean.IR
open FVM

/-- **The front end's options for proofs**: `requireTarget`. A theorem is about the program LLVM
compiles, so the module must state its target, `target datalayout` (`Elab.targetDataLayout`) and
an x86-64 Linux GNU `target triple` (`Elab.strictTripleOk`). Without either, LLVM's tools would
read it with the default layout (`i64:32:64`, LangRef c46feed:3708-3729) and the triple they
default to; with a triple and no layout, `opt` and `llc` derive the layout from the triple. The
elaborator's default reads a missing triple as x86-64 Linux and a missing layout with LangRef's
default specifications: a theorem about that says nothing about what LLVM compiles unless the module
states it. Alias metadata is not refused here (`noAliasMd`): Clang `-O1`/`-O2` output carries
`!tbaa`, which no step reads; `ll_def` declares it as the module's alias table (`name.aa`), which
the safety claim `SafeCall m name.aa` judges. A `SafeCallStrip` proof holds for the module without
it (`llvm2lean-run --emit-verified`), whose digest a proof file can pin with `(digest := "…")` on
`ll_def` / `ll_def_file` or with `#guard (Frontend.verifiedDigest src).toOption == some "…"`
(`Frontend/Verified.lean`). -/
def llOptions : LLVM2Lean.Frontend.Elab.Options := { requireTarget := true }

/-- Check the verified digest of a parsed module (the SHA-256 of `Frontend.verifiedTextOf rm`, as
`Frontend.verifiedDigest` computes it from the text) against `expected`, when one is given: the
`(digest := "…")` pin of `ll_def`, `ll_def_file`, `ll_module%` and `ll_module_file%`. -/
def checkVerifiedDigest (rm : LLVM2Lean.Frontend.Raw.Module) :
    Option String → Except String Unit
  | none => pure ()
  | some expected =>
    let actual := LLVM2Lean.Frontend.sha256Hex (LLVM2Lean.Frontend.verifiedTextOf rm).toUTF8
    if actual == expected then pure ()
    else throw s!"verified digest mismatch: expected {expected}, got {actual}"

/-- Elaborate `.ll` text to a module at elaboration time under `llOptions`, or fail with the front
end's error. With `digest?`, the text's verified digest must be the one given
(`checkVerifiedDigest`), checked before elaboration. -/
def elabLL (src : String) (digest? : Option String := none) :
    Except String LLVM2Lean.IR.Module := do
  let rm ← LLVM2Lean.Frontend.parseModule src
  checkVerifiedDigest rm digest?
  let m ← LLVM2Lean.Frontend.elaborateWith llOptions rm
  m.wf
  return m

/-- Elaborate `.ll` text to a module and its alias table (`Elab.elabModuleAA`, docs: metadata,
"Alias metadata") at elaboration time under `llOptions`, both checked (`Module.wf`,
`AATable.check`), or fail with the front end's error. The module and the digest check are
`elabLL`'s. -/
def elabLLAA (src : String) (digest? : Option String := none) :
    Except String (LLVM2Lean.IR.Module × LLVM2Lean.IR.AATable) := do
  let rm ← LLVM2Lean.Frontend.parseModule src
  checkVerifiedDigest rm digest?
  let (m, T) ← LLVM2Lean.Frontend.Elab.elabModuleAA rm llOptions
  m.wf
  T.check m
  return (m, T)

/-- Syntax category for the optional verified-digest pin `(digest := "…")` on `ll_def`,
`ll_def_file`, `ll_module%`, and `ll_module_file%`. -/
declare_syntax_cat llDigestOpt

/-- Optional verified-digest pin `(digest := "…")`: checks `Frontend.verifiedDigest` of the parsed
module against the expected 64-hex-digit SHA-256 of its stripped text (`Frontend/Verified.lean`). -/
syntax "(" &"digest" " := " str ")" : llDigestOpt

private def extractDigest? : Option (TSyntax `llDigestOpt) → Option String
  | none => none
  | some stx =>
    match stx with
    | `(llDigestOpt| (digest := $d:str)) => some d.getString
    | _ => none

/-- Read the `.ll` file at `relPath`, relative to the directory of the Lean file being elaborated,
as `include_str` does. Like `include_str`, it does not make the file a dependency of the Lean file:
Lake rebuilds the Lean file when its source, its imports or its library's `extraDepTargets`
change, not when only the `.ll` file does. A `(digest := "…")` pin therefore catches a changed file
at the next rebuild of the Lean file; to rebuild on every change to the file, list an `input_file`
target for it in the library's `extraDepTargets`. Errors name the file by `relPath`, as written. -/
private def readRelativeLL (who : String) (relPath : String) : CoreM String := do
  let src : System.FilePath := ← getFileName
  let some dir := src.parent | throwError "{who}: no parent directory for {src}"
  try
    IO.FS.readFile (dir / relPath)
  catch e =>
    throwError "{who}: cannot read {relPath}: {e.toMessageData}"

open Lean Elab Term in
/-- `elabLL` on `src`, as a closed `Expr` literal (`ToExpr`), or `who`'s error. -/
private def elabLLTerm (who : String) (src : String) (digest? : Option String) :
    TermElabM Expr :=
  match elabLL src digest? with
  | .error e => throwError "{who}: {e}"
  | .ok m => return toExpr m

open Lean Elab Term in
/-- `ll_module% "…"`: the module of an `.ll` text, as a closed `Expr` literal (`ToExpr`). -/
elab "ll_module% " s:str d:(llDigestOpt)? : term =>
  elabLLTerm "ll_module%" s.getString (extractDigest? d)

open Lean Elab Term in
/-- `ll_module_file% "path"` (optionally followed by `(digest := "…")`): the module of the `.ll`
file at `path`, resolved relative to the current Lean file, as a closed `Expr` literal (`ToExpr`)
without embedding the `.ll` text as a string literal. -/
elab "ll_module_file% " path:str d:(llDigestOpt)? : term => do
  let text ← readRelativeLL "ll_module_file%" path.getString
  elabLLTerm s!"ll_module_file% ({path.getString})" text (extractDigest? d)

/-! Re-exported for callers that format values back through `Repr` (`FrontendKit/Literal.lean`). -/
export FVM.FrontendKit (reprTerm)

/-- The source labels of each defined function's blocks, indexed by `IR.Label`. **The elaborator
numbers the reachable blocks in reverse post-order** (`Frontend/Elab/Cfg.lean`), not in source
order: label `0` is the entry, every block comes after its immediate dominator, and in a diamond
the label after the entry is often the *false* successor. A cut map is keyed on these labels. -/
def blockLabels (src : String) : Except String (List (List String)) := do
  let rm ← LLVM2Lean.Frontend.parseModule src
  rm.functions.filterMapM fun fn => do
    match fn.body with
    | none => return none
    | some body =>
      let g ← LLVM2Lean.Frontend.Elab.bodyCfg body
      let arr := body.toArray
      return some (g.order.toList.map fun raw =>
        (arr[raw]?.map fun b => LLVM2Lean.Frontend.Elab.showName "%" b.label).getD "?")

/-- The fields of `IR.Module`, in order, each of which `ll_def` builds from the elaborator's
module. `ll_def` checks this list against the structure's fields, so that a field added to `Module`
stops `ll_def` instead of taking its default value in every literal: the module a proof is about
must be the one the interpreter runs, side tables included (`localFns` and `localGlobals` decide
what the environment can name, `unnamedFns` which addresses are observable, `mpOpen` which loops'
progress LangRef leaves open). -/
def llDefFields : List Name :=
  [`globals, `decls, `funcs, `unnamedFns, `target, `kernels, `mpLatches, `mpOpen, `localGlobals,
    `localFns]

open Lean Elab Command in
/-- A field of the elaborated module as a term (`reprTerm`), or `ll_def`'s error naming it.
Kept for downstream callers that still build modules through `FVM.FrontendKit.defProgram`; new
callers should prefer `declareModuleExpr` and `Lean.ToExpr`. -/
def llDefField {α : Type} [Repr α] (env : Environment) (what : String) (a : α) :
    CommandElabM Lean.Term := do
  let some t := (reprTerm env a).toOption | throwError "ll_def: cannot re-read {what}"
  return t

open Lean Elab Command in
/-- Resolve a command identifier to its full declaration name in the current namespace, stripping a
leading `_root_` prefix just as `def` does. -/
private def resolveDeclName (id : Ident) : CommandElabM Name := do
  let raw := id.getId
  if raw.getRoot == `_root_ then
    return raw.replacePrefix `_root_ .anonymous
  else
    return (← getCurrNamespace) ++ raw

open Lean Elab Command in
/-- Add and compile a closed `Expr` definition, recording its declaration range from the invoking
command syntax. When `reducible` is true, the definition gets `.abbrev` hints and `@[reducible]`
status so that `simp` / `vcgen` unfold it without unfolding the enclosing module. -/
private def addExprDef (stx : Syntax) (id : Ident) (name : Name) (ty val : Expr)
    (reducible : Bool := false) : CommandElabM Unit := do
  let env ← getEnv
  let hints :=
    if reducible then .abbrev
    else .regular (getMaxHeight env val + 1)
  liftCoreM <| addAndCompile <| .defnDecl {
    name, levelParams := [], type := ty, value := val, hints, safety := .safe }
  if reducible then
    setReducibilityStatus name .reducible
  liftCoreM <| enableRealizationsForConst name
  addDeclarationRangesFromSyntax name stx id

open Lean Elab Command in
/-- Build `List.toArray [f0, f1, …]` as an `Expr` of type `Array IR.Func` from the declared
function constants. -/
private def mkFuncArrayExpr (fnNames : Array Name) : Expr :=
  let funcTy := Lean.mkConst ``LLVM2Lean.IR.Func
  let nil := mkApp (Lean.mkConst ``List.nil [0]) funcTy
  let cons := mkApp (Lean.mkConst ``List.cons [0]) funcTy
  let listExpr := fnNames.foldr (fun n acc => mkApp2 cons (Lean.mkConst n) acc) nil
  mkApp2 (Lean.mkConst ``List.toArray [0]) funcTy listExpr

open Lean Elab Command in
/-- Declare an elaborated module `m` of `.ll` text `src` as `id : IR.Module` directly via
`Lean.ToExpr` (`Frontend/ToExpr.lean`), with each defined function `i` as a reducible literal
`id.f<i> : IR.Func`, lookup lemma `id.get_f<i> : id.funcs[i]? = some id.f<i>`, and source block
labels `id.labels_f<i> : List String`. Checks `llDefFields` so every field of `IR.Module` is
preserved, and records declaration ranges from `stx` / `id`. Reusable by downstream front ends that
elaborate a module under custom `Elab.Options` before declaring it. -/
def declareModuleExpr (who : String) (stx : Syntax) (id : Ident) (src : String)
    (m : LLVM2Lean.IR.Module) : CommandElabM Unit := do
  let env ← getEnv
  unless (getStructureFields env ``LLVM2Lean.IR.Module).toList == llDefFields do
    throwError "{who}: IR.Module's fields are not llDefFields; build every field"
  let fullName ← resolveDeclName id
  let funcTy := Lean.mkConst ``LLVM2Lean.IR.Func
  let mut fnNames : Array Name := #[]
  for h : i in [0:m.funcs.size] do
    let fname := fullName ++ Name.mkSimple s!"f{i}"
    addExprDef stx id fname funcTy (toExpr m.funcs[i]) (reducible := true)
    fnNames := fnNames.push fname
  let modVal := mkAppN (Lean.mkConst ``LLVM2Lean.IR.Module.mk) #[
    toExpr m.globals,
    toExpr m.decls,
    mkFuncArrayExpr fnNames,
    toExpr m.unnamedFns,
    toExpr m.target,
    toExpr m.kernels,
    toExpr m.mpLatches,
    toExpr m.mpOpen,
    toExpr m.localGlobals,
    toExpr m.localFns
  ]
  addExprDef stx id fullName (Lean.mkConst ``LLVM2Lean.IR.Module) modVal
  let modCIdent := mkCIdent fullName
  let projFuncs := mkCIdent (``LLVM2Lean.IR.Module ++ `funcs)
  for h : i in [0:fnNames.size] do
    let gid := mkIdent (id.getId ++ Name.mkSimple s!"get_f{i}")
    let pid := mkCIdent fnNames[i]
    let ilit := Syntax.mkNumLit (toString i)
    elabCommand (← `(command| theorem $gid : ($projFuncs $modCIdent)[$ilit]? = some $pid := rfl))
  let some labels := (blockLabels src).toOption | throwError "{who}: block labels"
  let listStrTy := mkApp (Lean.mkConst ``List [0]) (Lean.mkConst ``String)
  for h : i in [0:labels.length] do
    let lname := fullName ++ Name.mkSimple s!"labels_f{i}"
    addExprDef stx id lname listStrTy (toExpr labels[i])

open Lean Elab Command in
/-- Core implementation of `ll_def` and `ll_def_file`: `elabLLAA` on `src` (with the digest check
when `digest?` is given), then declare `id : IR.Module`, its reducible function literals
`id.f<i>`, lookup lemmas `id.get_f<i>`, block label lists `id.labels_f<i>`, and alias table
`id.aa` directly as `Expr`s via `ToExpr`. -/
private def elabLLDef (who : String) (stx : Syntax) (id : Ident) (src : String)
    (digest? : Option String) : CommandElabM Unit := do
  let (m, T) ← match elabLLAA src digest? with
    | .error e => throwError "{who}: {e}"
    | .ok res => pure res
  declareModuleExpr who stx id src m
  let fullName ← resolveDeclName id
  addExprDef stx id (fullName ++ `aa) (Lean.mkConst ``LLVM2Lean.IR.AATable) (toExpr T)

open Lean Elab Command in
/-- `ll_def name "…"` (optionally followed by `(digest := "…")`): the module of an `.ll` text as
`name : IR.Module`, with each defined function `i` a separate literal `name.f<i> : IR.Func` (in the
current namespace, like `name`; reducible, so that `vcgen`'s simplifier sees its blocks),
`name.labels_f<i> : List String`, the source label of each block by its `IR.Label` (blocks are
numbered in reverse post-order, see `blockLabels`; `#eval name.labels_f0` shows them), and
`name.get_f<i> : name.funcs[i]? = some name.f<i>`, and `name.aa : IR.AATable`, the module's alias
table (`elabLLAA`): the alias metadata the text carries, which the safety claim `SafeCall` judges
(`SafeCall m name.aa`; `rfl` proves `name.aa.noTags = true` for a text without it). -/
elab "ll_def " id:ident s:str d:(llDigestOpt)? : command => do
  elabLLDef "ll_def" (← getRef) id s.getString (extractDigest? d)

open Lean Elab Command in
/-- `ll_def_file name "path"` (optionally followed by `(digest := "…")`): as `ll_def`, reading the
`.ll` text directly from `path` relative to the directory of the Lean file being elaborated,
without embedding the `.ll` contents as a Lean string literal in the source file or syntax tree.
When `(digest := "…")` is given, elaboration checks that `Frontend.verifiedDigest` of the file
matches the expected SHA-256 hex string before declaring the module. -/
elab "ll_def_file " id:ident path:str d:(llDigestOpt)? : command => do
  let text ← liftCoreM <| readRelativeLL "ll_def_file" path.getString
  elabLLDef s!"ll_def_file ({path.getString})" (← getRef) id text (extractDigest? d)

end LLVM2Lean.IR
