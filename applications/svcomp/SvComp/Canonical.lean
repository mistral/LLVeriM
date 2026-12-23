import SvComp.Check
import SvComp.Logic
import SvComp.OverflowLogic
import SvComp.BigStepTotal
import SvComp.InitGlobals
import LLVM2Lean.Frontend.LLDef

namespace SvComp
open LLVM2Lean.IR

private def extractSvCompDigest? : Option (Lean.TSyntax `llDigestOpt) → Option String
  | none => none
  | some stx =>
    match stx with
    | `(llDigestOpt| (digest := $d:str)) => some d.getString
    | _ => none

open Lean in
/-- Read the `.ll` file at `relPath` as raw bytes, relative to the directory of the Lean file being
elaborated, as `ll_def_file` and `include_str` do. Like `include_str`, it does not make the file a
dependency of the Lean file: Lake rebuilds the Lean file when its source, its imports or its
library's `extraDepTargets` change, not when only the `.ll` file does. A `(digest := "…")` pin
therefore catches a changed file at the next rebuild of the Lean file; to rebuild on every change
to the file, list an `input_file` target for it in the library's `extraDepTargets`. Errors name
the file by `relPath`, as written. -/
private def readRelativeLLBytes (who : String) (relPath : String) : CoreM ByteArray := do
  let src : System.FilePath := ← getFileName
  let some dir := src.parent | throwError "{who}: no parent directory for {src}"
  try
    IO.FS.readBinFile (dir / relPath)
  catch e =>
    throwError "{who}: cannot read {relPath}: {e.toMessageData}"

open Lean in
/-- `SvComp.load` on raw `.ll` bytes (with the optional verified-digest check before elaboration),
lifting errors into `CoreM`. -/
private def loadChecked (who : String) (bytes : ByteArray)
    (digest? : Option String := none) : CoreM LLVM2Lean.IR.Module :=
  match load bytes digest? with
  | .error why => throwError "{who}: {why}"
  | .ok m => return m

open Lean Elab Term in
/-- A closed immutable module literal, parsed with exactly the executable's proof options and
emitted directly as a kernel `Expr` via `Lean.ToExpr`. Failure is an elaboration error, never a
default empty module. An optional `(digest := "…")` checks `Frontend.verifiedDigest`. -/
elab "svcomp_module% " src:str d:(llDigestOpt)? : term => do
  let m ← loadChecked "svcomp_module%" src.getString.toUTF8 (extractSvCompDigest? d)
  return toExpr m

open Lean Elab Term in
/-- `svcomp_module_file% "path"` (optionally followed by `(digest := "…")`): as `svcomp_module%`,
reading the `.ll` file directly relative to the current Lean file without embedding its contents
as a string literal. -/
elab "svcomp_module_file% " path:str d:(llDigestOpt)? : term => do
  let bytes ← readRelativeLLBytes "svcomp_module_file%" path.getString
  let m ← loadChecked s!"svcomp_module_file% ({path.getString})" bytes (extractSvCompDigest? d)
  return toExpr m

open Lean Elab Command in
/-- Declare an elaborated module `m` of `.ll` text `src` as `id : IR.Module`, with each defined
function `i` a separate reducible literal `id.f<i> : IR.Func`, `id.labels_f<i> : List String`,
and `id.get_f<i> : id.funcs[i]? = some id.f<i>`. Delegates to `LLVM2Lean.IR.declareModuleExpr`
so terms are emitted directly via `Lean.ToExpr` and checked against `llDefFields`. -/
def declareModule (what : String) (id : Ident) (src : String) (m : LLVM2Lean.IR.Module) :
    CommandElabM Unit := do
  declareModuleExpr what (← getRef) id src m

open Lean Elab Command in
/-- Named variant for statements and proofs: the same module as
`svcomp_module%`, declared with one reducible literal per defined function (`id.f<i>`,
`id.get_f<i>`, `id.labels_f<i>`; `declareModule`), which the program logic's walks
(`llvm_bwalk`, `llvm_lvcgen`) unfold. An optional `(digest := "…")` checks
`Frontend.verifiedDigest`. -/
elab "svcomp_def " id:ident src:str d:(llDigestOpt)? : command => do
  let text := src.getString
  let m ← liftCoreM <| loadChecked "svcomp_def" text.toUTF8 (extractSvCompDigest? d)
  declareModule "svcomp_def" id text m

open Lean Elab Command in
/-- `svcomp_def_file name "path"` (optionally followed by `(digest := "…")`): as `svcomp_def`,
reading the `.ll` file directly relative to the directory of the Lean file being elaborated,
without embedding the `.ll` contents as a Lean string literal in the source file or syntax tree. -/
elab "svcomp_def_file " id:ident path:str d:(llDigestOpt)? : command => do
  let bytes ← liftCoreM <| readRelativeLLBytes "svcomp_def_file" path.getString
  let who := s!"svcomp_def_file ({path.getString})"
  let m ← liftCoreM <| loadChecked who bytes (extractSvCompDigest? d)
  let some text := String.fromUTF8? bytes | throwError "{who}: file is not valid UTF-8"
  declareModule who id text m

/-- **The canonical property** of a module for the property that `cfg` selects, about the module
and the target that `cfg` names. -/
def CanonicalProperty (cfg : Config) (m : Module) : Prop :=
  match cfg.property with
  | .unreachCall => UnreachCall m cfg.target
  | .validMemsafety => ValidMemSafety m
  | .noOverflow => NoOverflow m
  | .termination => Terminates m

/-- The configuration of a property's big-step obligation: the property's own for unreach-call,
`memConfig` (which `ValidMemSafety` admits under) for valid-memsafety, `ovConfig` for
no-overflow, `termConfig` for termination. -/
def bigStepConfig (cfg : Config) : Config :=
  match cfg.property with
  | .unreachCall => { target := cfg.target }
  | .validMemsafety => memConfig
  | .noOverflow => ovConfig
  | .termination => termConfig

/-- **The canonical safety property from a big-step obligation** (`SvComp/BigStep.lean`):
admission, an initialisation into `Init`, and a big-step call of `main` from `Init` with no bad
outcome. Partial correctness does not establish termination, which has its own obligation
(`canonicalProperty_of_bigStepTerminates`). -/
theorem canonicalProperty_of_bigStep {cfg : Config} {m : Module} {main : FnId} {Init : St → Prop}
    (h : BigStepSafe (bigStepConfig cfg) m main Init)
    (hp : cfg.property ≠ .termination := by decide) : CanonicalProperty cfg m := by
  unfold bigStepConfig at h
  unfold CanonicalProperty
  split
  · rename_i hp; rw [hp] at h; exact unreachCall_of_bigStep h
  · rename_i hp; rw [hp] at h; exact validMemSafety_of_bigStep h
  · rename_i hp; rw [hp] at h; exact noOverflow_of_bigStep h
  · rename_i hp'; exact absurd hp' hp

/-- **The canonical termination property from a big-step total-correctness obligation**
(`SvComp/BigStepTotal.lean`): admission, an initialisation into `Init`, and a big-step call of
`main` from `Init` that terminates with no outcome termination rules out (`TermOK`). -/
theorem canonicalProperty_of_bigStepTerminates {cfg : Config} {m : Module} {main : FnId}
    {Init : St → Prop} (hp : cfg.property = .termination)
    (h : BigStepTerminates m main Init) : CanonicalProperty cfg m := by
  unfold CanonicalProperty
  rw [hp]
  exact terminates_of_bigStep h

/-- Admission by evaluation: `by decide +kernel` proves the hypothesis on a literal module. -/
theorem admit_of_toOption {cfg : Config} {m : Module} {main : FnId}
    (h : ((admitModule cfg m).toOption == some main) = true) : admitModule cfg m = .ok main := by
  cases ha : admitModule cfg m with
  | error e => rw [ha] at h; simp [Except.toOption] at h
  | ok v => rw [ha] at h; simp [Except.toOption] at h; rw [h]

theorem canonicalViolation_not_property {cfg : Config} {m : Module}
    (h : CanonicalViolation cfg m) : ¬ CanonicalProperty cfg m := by
  cases hp : cfg.property with
  | unreachCall =>
    simp only [CanonicalViolation, hp] at h
    simpa [CanonicalProperty, hp] using reachableError_not_unreachCall h
  | validMemsafety =>
    simp only [CanonicalViolation, hp] at h
    simpa [CanonicalProperty, hp] using memoryViolation_not_validMemSafety h
  | noOverflow =>
    simp only [CanonicalViolation, hp] at h
    simpa [CanonicalProperty, hp] using overflowViolation_not_noOverflow h
  | termination => simp only [CanonicalViolation, hp] at h

end SvComp
