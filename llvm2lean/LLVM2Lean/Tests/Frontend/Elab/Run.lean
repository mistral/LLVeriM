import LLVM2Lean.Frontend.Elab
import LLVM2Lean.IR.Syntax.Wf

/-!
# Elaboration driver

`Tests.Frontend.Elab.Run.main [F.ll, …]` parses and elaborates each file and prints one line per
file: `elab-ok` with the number of functions and whether `IR.Module.wf` accepts the result, or the
first error. The `ll-elab` executable runs it (`lake exe ll-elab F.ll …`, root
`MainElabRun.lean`).

* `--per-function`: each definition is elaborated on its own (`Elab.elabModuleReport` stubs a
  failing one), one line `FILE @f ok|wf-error: …|error: …` per definition, `wf` being
  `IR.Func.wf`;
* `--pending`: elaborate with `Elab.Options.pending` (keep the constructs whose semantics is not
  checked exactly yet: `inrange` on constant `getelementptr`, `initializes`);
* `--assume-unmodelled`: elaborate with the (unsound) measurement option
  `Elab.Options.assumeUnmodelled`;
* `--gpu`: elaborate with `Elab.Options.gpu` (the `nvptx64` target and its address spaces).
-/

open LLVM2Lean FVM LLVM2Lean.Frontend

def wfLine (m : IR.Module) : String :=
  match m.wf with
  | .ok () => "ok"
  | .error e => s!"wf-error: {e}"

def Tests.Frontend.Elab.Run.main (args : List String) : IO UInt32 := do
  let perFn := args.contains "--per-function"
  let opts : Elab.Options :=
    { assumeUnmodelled := args.contains "--assume-unmodelled", pending := args.contains "--pending"
      gpu := args.contains "--gpu" }
  let elaborate := elaborateWith opts
  let files := args.filter fun a => !a.startsWith "--"
  let mut bad : UInt32 := 0
  for file in files do
    let src ← IO.FS.readFile file
    match parseModule src with
    | .error e => IO.println s!"{file}: parse-error: {e}"; bad := 1
    | .ok rm =>
      if perFn then
        match Elab.elabModuleReport rm opts (report := true) with
        | .error e => IO.println s!"{file} <module> error: {e}"; bad := 1
        | .ok (m, failed) =>
          for fn in m.funcs do
            match failed.find? (·.1 == fn.name) with
            | some (_, e) => IO.println s!"{file} @{fn.name} error: {e}"
            | none =>
              let r := match IR.Func.wf m fn with
                | .ok () => "ok"
                | .error e => s!"wf-error: {e}"
              IO.println s!"{file} @{fn.name} {r}"
      else
        match elaborate rm with
        | .ok m => IO.println s!"{file}: elab-ok ({m.funcs.size} functions) {wfLine m}"
        | .error e => IO.println s!"{file}: error: {e}"; bad := 1
  return bad
