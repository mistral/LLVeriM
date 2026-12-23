import Interp

/-!
# Tests of `llvm2lean-run`'s rejection stages (`Interp.lean`, `stage`)

A rejection keeps its verdict, `unsupported`, and `stage` says which step of the pipeline produced
it: `parse`, `elab` and `wf` reject the module statically, `run` covers everything after the
checker (the file's flags, `main`, and constructs met while running). The `wf` examples are
rejected by LLVM's verifier too (`llvm-as` 23.1.3): `ret i64` in an `i32` function
("value doesn't match function result type"), and `dereferenceable` on an integer ("Attribute
'dereferenceable(4)' applied to incompatible type!").
-/

namespace LLVM2Lean.Tests.InterpCli.Stage

open LLVM2Lean FVM LLVM2Lean.IR LLVM2Lean.Interp

/-- Run `src` as file `t.ll`. -/
def run (src : String) (mode : Mode := .det) : Record := runFile 10000 "t.ll" src.toUTF8 mode

/-- Verdict, stage and the start of the detail. -/
def rejection (r : Record) : String × String × String :=
  (r.verdict, r.stage.name, ((r.detail.getD "").splitOn ":").headD "")

/-- A missing closing brace: a parse error. -/
def parseErr := "define i32 @main() {\n  ret i32 0\n"

/-- An undefined value: an elaboration error. -/
def elabErr := "define i32 @main() {\n  ret i32 %y\n}\n"

/-- A return of the wrong type: the elaborator annotates it, `Module.wf` rejects it. -/
def wfRetErr := "define i32 @main() {\n  %x = add i32 0, 1\n  ret i64 0\n}\n"

/-- A pointer attribute on an integer parameter: `Module.wf` (`ParamAttrs.okFor`). -/
def wfAttrErr := "declare void @e(i32 dereferenceable(4))\ndefine i32 @main() {\n  ret i32 0\n}\n"

#guard rejection (run parseErr) == ("unsupported", "parse", "parse")
#guard rejection (run elabErr) == ("unsupported", "elab", "elaborate")
#guard rejection (run wfRetErr) == ("unsupported", "wf", "wf")
#guard rejection (run wfAttrErr) == ("unsupported", "wf", "wf")

-- After the checker: a flag we do not model, no `main`, a construct met while running.
#guard rejection (run "; ORACLE-ARGS: --vscale=4\ndefine i32 @main() {\n  ret i32 0\n}\n") ==
  ("unsupported", "run", "ORACLE-ARGS --vscale=4 not honoured")
#guard rejection (run "define i32 @f() {\n  ret i32 0\n}\n") ==
  ("unsupported", "run", "no function main")
-- (The module states x86-64's layout, which `i128` reads: without one the front end rejects it.)
#guard rejection (run "target datalayout = \"e-m:e-p270:32:32-p271:32:32-p272:64:64-i64:64-i128:128-f80:128-n8:16:32:64-S128\"\ndefine i32 @main() {\n  %p = alloca i128\n  store volatile i128 1, ptr %p\n  ret i32 0\n}\n") ==
  ("unsupported", "run", "volatile store of a type, width or alignment the semantics does not run (scalars of 1, 2, 4 or 8 natural bytes)")
-- The front end and the checker come before the flags: invalid IR is reported as such.
#guard rejection (run ("; ORACLE-ARGS: --vscale=4\n" ++ elabErr)) == ("unsupported", "elab", "elaborate")
-- A run that reached the machine is at stage `run`, with its counts; a static rejection has none.
#guard (run "define i32 @main() {\n  ret i32 0\n}\n").stage == .run
#guard (run elabErr).choices.isNone && (run wfRetErr).choices.isNone

-- The JSON fields; a seeded or sampled rejection keeps its mode, and its outcomes are its own.
#guard (run wfRetErr).render.endsWith
  "\"stage\": \"wf\", \"internal_choices\": null, \"alloc_choices\": null, \"layout_choices\": null}"
#guard (run elabErr (.seed 2)).mode == "oseed:2" && (run elabErr (.seed 2)).stage == .elab
#guard ((run parseErr (.outcomes 3)).outcomes.getD []).map (·.2) == [["det"]]

end LLVM2Lean.Tests.InterpCli.Stage
