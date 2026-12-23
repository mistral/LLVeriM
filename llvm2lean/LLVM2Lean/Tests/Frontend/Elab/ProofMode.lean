import LLVM2Lean.Frontend.Elab
import LLVM2Lean.IR.Syntax.Wf
import LLVM2Lean.Frontend.LLDef

/-!
# Tests of the elaborator's proof modes, its triple test, and of call-site `noalias`

* `Options.requireTarget`: a module must state `target datalayout` and `target triple`, and the
  triple must be x86-64 Linux GNU (`Elab.strictTripleOk`). The default still reads a module
  without them as x86-64 Linux.
* The default triple test (`Elab.tripleError?`): a triple LLVM 23.1.3 reads as x86-64 Linux with
  the layout `targetDataLayout`. It rejects x32 (`-gnux32`, `-muslx32`: 32-bit pointers), an OS
  that is not the third component (`x86_64-apple-darwin-linux`, the vendorless
  `x86_64-linux-gnu`), an unknown architecture, Mach-O and COFF; it admits, and `requireTarget`
  rejects, the other LP64 environments (`-musl`, `-android`, `-ohos`, none), `x86_64h`, an OS
  version and `-gnu-elf`. The guards pin both lists, so that a change of the default shows up.
* Proof loading (`IR.elabLL`, `ll_def`, `ll_module%`) elaborates under `requireTarget`
  (`IR.llOptions`), and a module it accepts elaborates as by default. `ll_def`'s module is the
  elaborator's, every field of it, side tables included.
* `Options.noAliasMd`: `LLVM2Lean/Tests/Frontend/Strip.lean`.
* Call-site `noalias` on a pointer argument is `unsupported`, at every kind of callee; on a
  non-pointer it stays invalid IR for `Module.wf` (LLVM: "Attribute 'noalias' applied to
  incompatible type!", `corpus/neg/cases/int-attr-call-arg-noalias.ll`). The return value's
  `noalias`, on a declaration (`malloc`) or a call, and a definition's `noalias` parameter are
  unchanged.
-/

namespace LLVM2Lean.Tests.Frontend.Elab.ProofMode

open LLVM2Lean FVM LLVM2Lean.Frontend LLVM2Lean.IR

/-- The elaboration error under `opts`, or `""`. -/
def errOf (s : String) (opts : Elab.Options := {}) : String :=
  match parseModule s with
  | .error e => "parse: " ++ e
  | .ok rm => match elaborateWith opts rm with
    | .ok _ => ""
    | .error e => e

/-- Elaboration under `opts` succeeds and the checker accepts the result. -/
def wfOk (s : String) (opts : Elab.Options := {}) : Bool :=
  match parseModule s with
  | .error _ => false
  | .ok rm => match elaborateWith opts rm with
    | .ok m => m.check
    | .error _ => false

def proof : Elab.Options := { requireTarget := true }

def dl := "target datalayout = \"e-m:e-p270:32:32-p271:32:32-p272:64:64-i64:64-i128:128-f80:128-n8:16:32:64-S128\"\n"
def triple (t : String) := s!"target triple = \"{t}\"\n"
def body := "define i32 @main() {\n  ret i32 0\n}\n"

/-! ## `requireTarget` -/

#guard wfOk (dl ++ triple "x86_64-unknown-linux-gnu" ++ body) proof
#guard wfOk (dl ++ triple "x86_64-pc-linux-gnu" ++ body) proof
-- The vendorless `x86_64-linux-gnu` is OS `gnu` to LLVM (`Elab.tripleParts`): rejected.
#guard errOf (dl ++ triple "x86_64-linux-gnu" ++ body) proof ==
  "unsupported target triple x86_64-linux-gnu: proofs require x86-64 Linux GNU, \
  x86_64-<vendor>-linux-gnu (--require-target)"
#guard errOf body proof == "unsupported module without a target datalayout: LLVM would read it \
  with its default layout, not x86-64's (--require-target)"
-- With a triple, LLVM's tools derive the layout from it; the message says so.
#guard errOf (triple "x86_64-unknown-linux-gnu" ++ body) proof == "unsupported module without a \
  target datalayout: a proof states the layout it assumes; LLVM's tools would derive one from the \
  triple (--require-target)"
#guard errOf (dl ++ body) proof == "unsupported module without a target triple (--require-target)"
#guard errOf (dl ++ triple "x86_64-unknown-linux-gnux32" ++ body) proof ==
  "unsupported target triple x86_64-unknown-linux-gnux32: proofs require x86-64 Linux GNU, \
  x86_64-<vendor>-linux-gnu (--require-target)"
-- The legacy layout (no `i128:128`) is accepted, as by default.
#guard wfOk ("target datalayout = \"e-m:e-p270:32:32-p271:32:32-p272:64:64-i64:64-f80:128-n8:16:32:64-S128\"\n" ++
  triple "x86_64-unknown-linux-gnu" ++ body) proof

/-! ## The triples: strict, default, rejected

What LLVM 23.1.3 makes of each probed triple (`llvm-as | llvm-dis`, then `llc -O1` on a module
with that triple and no layout: the folded size of a `ptr`, and the stack guard of an `sspreq`
function, Linux's `%fs:40` or a global):

| triple | `ptr` | stack guard | here |
|---|---|---|---|
| `x86_64-{unknown,pc}-linux-gnu` | 8 | `%fs:40` | strict |
| `x86_64-pc-linux-gnu-elf`, `x86_64-pc-linux5.10-gnu`, `x86_64-pc-linux-musl`, `…-linux-android`, `…-linux-ohos`, `x86_64-unknown-linux`, `x86_64h-…-linux-gnu` | 8 | `%fs:40` | default |
| `x86_64-unknown-linux-gnux32`, `x86_64-pc-linux-muslx32` | **4** | `%fs:40` | rejected |
| `x86_64-linux-gnu`, `x86_64-linux`, `x86_64-linux-android21`, `x86_64-pc-none-linux` | 8 | global | rejected |
| `x86_64-apple-darwin-linux` | 8 | `___stack_chk_guard@GOTPCREL`, symbol `_psize` (Mach-O) | rejected |
| `x86_64-pc-linux-gnu-macho` | 8 | symbol `_f` (Mach-O) | rejected |
| `x86_64-pc-linux-gnu-coff` | `llc`: "cannot initialize MC for non-Windows COFF object files" | | rejected |
| `x86_64_foo-unknown-linux-gnu` | `llc`: "unable to get target" | | rejected |

`llvm-as | llvm-dis` keeps every triple as written (no normalisation); Clang writes
`x86_64-unknown-linux-gnu` for `--target=x86_64-linux-gnu` and the layout `targetDataLayout` for
every LP64 one above, `p:32:32` added for `x86_64-linux-gnux32`. -/

#guard ["x86_64-unknown-linux-gnu", "x86_64-pc-linux-gnu", "x86_64-redhat-linux-gnu"].all
  Elab.strictTripleOk
/-- Triples the default admits and `requireTarget` rejects: other C libraries, no environment,
`x86_64h`, an OS version, an explicit ELF object format. -/
def defaultOnly : List String :=
  ["x86_64-pc-linux-musl", "x86_64-unknown-linux-android", "x86_64-unknown-linux-android21",
   "x86_64-unknown-linux-ohos", "x86_64-unknown-linux", "x86_64h-unknown-linux-gnu",
   "x86_64-pc-linux5.10-gnu", "x86_64-unknown-linux-gnu-elf"]
#guard defaultOnly.all fun t => Elab.tripleOk t && !Elab.strictTripleOk t
#guard defaultOnly.all fun t => wfOk (dl ++ triple t ++ body)
#guard defaultOnly.all fun t => wfOk (triple t ++ body)
#guard defaultOnly.all fun t => (errOf (dl ++ triple t ++ body) proof).startsWith
  "unsupported target triple"
/-- Triples that name x86-64 and Linux somewhere, which the default rejects: LLVM reads 32-bit
pointers, another OS or none, an unknown architecture, or another object format. All but the
last were accepted before (`x86_64…` containing `linux`). -/
def rejected : List String :=
  ["x86_64-unknown-linux-gnux32", "x86_64-pc-linux-muslx32", "x86_64-apple-darwin-linux",
   "x86_64-linux-gnu", "x86_64-linux", "x86_64-linux-android21", "x86_64-pc-none-linux",
   "x86_64_foo-unknown-linux-gnu", "x86_64-pc-linux-gnu-macho", "x86_64-pc-linux-gnu-coff",
   "x86_64-pc-linux-gnu-xcoff", "x86_64"]
#guard rejected.all fun t => !Elab.tripleOk t && !Elab.strictTripleOk t
#guard rejected.all fun t => (errOf (dl ++ triple t ++ body)).startsWith
  "unsupported target triple"
#guard rejected.all fun t => (errOf (triple t ++ body)).startsWith "unsupported target triple"
#guard rejected.all fun t => (errOf (dl ++ triple t ++ body) proof).startsWith
  "unsupported target triple"
-- The messages say what LLVM reads.
#guard errOf (triple "x86_64-unknown-linux-gnux32" ++ body) ==
  "unsupported target triple x86_64-unknown-linux-gnux32: the semantics fixes x86-64 Linux; \
  the environment gnux32 is x32, with 32-bit pointers"
#guard errOf (triple "x86_64-apple-darwin-linux" ++ body) ==
  "unsupported target triple x86_64-apple-darwin-linux: the semantics fixes x86-64 Linux; \
  LLVM reads the operating system darwin, the third component"
#guard errOf (triple "x86_64-linux-gnu" ++ body) ==
  "unsupported target triple x86_64-linux-gnu: the semantics fixes x86-64 Linux; \
  LLVM reads the operating system gnu, the third component"
#guard errOf (triple "x86_64-pc-linux-gnu-macho" ++ body) ==
  "unsupported target triple x86_64-pc-linux-gnu-macho: the semantics fixes x86-64 Linux; \
  LLVM reads the object format of gnu-macho, not ELF"
#guard errOf (triple "x86_64" ++ body) ==
  "unsupported target triple x86_64: the semantics fixes x86-64 Linux; LLVM \
  reads no operating system in it"
-- Other architectures and systems are rejected in both modes; another architecture keeps the
-- short message (pinned for `sparc` and `wasm32` in `corpus/expectations/expectations.tsv`).
#guard ["i686-pc-linux-gnu", "aarch64-unknown-linux-gnu", "x86_64-apple-macosx14.0.0",
  "x86_64-pc-windows-msvc", "amd64-unknown-linux-gnu"].all fun t =>
  (errOf (triple t ++ body)).startsWith "unsupported target triple" &&
  !Elab.strictTripleOk t
#guard errOf (triple "sparc-unknown-linux-gnu" ++ body) ==
  "unsupported target triple sparc-unknown-linux-gnu: the semantics fixes x86-64 Linux"
#guard errOf (triple "wasm32-unknown-unknown" ++ body) ==
  "unsupported target triple wasm32-unknown-unknown: the semantics fixes x86-64 Linux"
-- By default a module without a layout or triple is read as x86-64 Linux.
#guard wfOk body

/-! ## Proof loading: `elabLL`, `ll_def`, `ll_module%` -/

/-- `IR.elabLL`'s error, or `""`. -/
def llErr (s : String) : String :=
  match IR.elabLL s with
  | .ok _ => ""
  | .error e => e

def target := dl ++ triple "x86_64-unknown-linux-gnu"

#guard llErr (target ++ body) == ""
-- The legacy layout, as in `LLVM2Lean/Tests/Bench/B1`.
#guard llErr (s!"target datalayout = \"{Elab.legacyDataLayout}\"\n" ++ triple "x86_64-pc-linux-gnu" ++
  body) == ""
#guard llErr body == errOf body proof
#guard (llErr body).startsWith "unsupported module without a target datalayout"
#guard llErr (triple "x86_64-unknown-linux-gnu" ++ body) |>.startsWith
  "unsupported module without a target datalayout"
#guard llErr (dl ++ body) == "unsupported module without a target triple (--require-target)"
#guard (defaultOnly ++ rejected).all fun t => (llErr (dl ++ triple t ++ body)).startsWith
  "unsupported target triple"
-- `Module.wf` still runs after the elaborator.
#guard !(llErr (target ++ "declare void @f(i32)\ndefine i32 @main() {\n  \
  call void @f(i32 noalias 0)\n  ret i32 0\n}\n")).isEmpty
-- A module the proof mode accepts elaborates as by default (the module `ll_def` emits).
def callMod := target ++ "declare i32 @g(i32)\ndefine i32 @main() {\n  \
  %r = call i32 @g(i32 7)\n  ret i32 %r\n}\n"
#guard match IR.elabLL callMod, Frontend.elaborateText callMod with
  | .ok a, .ok b => reprStr a == reprStr b
  | _, _ => false

ll_def withTarget "
target datalayout = \"e-m:e-p270:32:32-p271:32:32-p272:64:64-i64:64-i128:128-f80:128-n8:16:32:64-S128\"
target triple = \"x86_64-unknown-linux-gnu\"
define i32 @main() {
  ret i32 0
}"
#guard withTarget.funcs.size == 1

/-! `ll_def`'s module is the elaborator's, every field of it: `ll_def_same name "…"` declares
`ll_def name "…"` and proves, by `rfl`, that its module is `ll_module%`'s literal of the same text,
which is the elaborator's whole module (`toExpr`). The texts set every field `llOptions` lets a module
set: `target` and `kernels` keep their defaults outside the GPU mode, which proof loading refuses
(the triple must be x86-64 Linux GNU), and the field list itself is checked by `ll_def`
(`llDefFields`). -/

/-- `ll_def name "…"`, and `name = ll_module% "…"` by `rfl`. -/
local macro "ll_def_same " id:ident s:str : command => do
  let d ← `(command| ll_def $id $s)
  let e ← `(command| example : $id = ll_module% $s := rfl)
  return ⟨Lean.mkNullNode #[d, e]⟩

-- Local symbols (`localGlobals`, `localFns`: the environment cannot name them) and an
-- `unnamed_addr` definition (`unnamedFns`: its address is not observable).
ll_def_same localSyms "
target datalayout = \"e-m:e-p270:32:32-p271:32:32-p272:64:64-i64:64-i128:128-f80:128-n8:16:32:64-S128\"
target triple = \"x86_64-unknown-linux-gnu\"
@g = internal global i32 0
define internal i32 @h() {
  %v = load i32, ptr @g
  ret i32 %v
}
define i32 @u() local_unnamed_addr {
  ret i32 1
}
define i32 @main() {
  %r = call i32 @h()
  ret i32 %r
}"
#guard localSyms.localGlobals == [0] && localSyms.localFns == [0] && localSyms.unnamedFns == [1]

-- A loop with two latches, one flagged `llvm.loop.mustprogress` (`mpLatches`) and one not, so
-- whether it owes progress is open (`mpOpen`).
ll_def_same openLoop "
target datalayout = \"e-m:e-p270:32:32-p271:32:32-p272:64:64-i64:64-i128:128-f80:128-n8:16:32:64-S128\"
target triple = \"x86_64-unknown-linux-gnu\"
define void @f(i32 %x) {
entry:
  br label %h
h:
  %c = icmp eq i32 %x, 0
  br i1 %c, label %a, label %b
a:
  br label %h, !llvm.loop !0
b:
  %d = icmp eq i32 %x, 1
  br i1 %d, label %h, label %e
e:
  ret void
}
!0 = distinct !{!0, !1}
!1 = !{!\"llvm.loop.mustprogress\"}"
#guard !openLoop.mpLatches.isEmpty && openLoop.mpOpen == [(0, 1)]

/--
error: ll_def: unsupported module without a target datalayout: LLVM would read it with its default layout, not x86-64's (--require-target)
-/
#guard_msgs in
ll_def noTarget "
define i32 @main() {
  ret i32 0
}"

/--
error: ll_module%: unsupported target triple x86_64-unknown-linux-musl: proofs require x86-64 Linux GNU, x86_64-<vendor>-linux-gnu (--require-target)
-/
#guard_msgs in
example : IR.Module := ll_module% "
target datalayout = \"e-m:e-p270:32:32-p271:32:32-p272:64:64-i64:64-i128:128-f80:128-n8:16:32:64-S128\"
target triple = \"x86_64-unknown-linux-musl\"
define i32 @main() {
  ret i32 0
}"

/-! ## File-based loading (`ll_def_file`, `ll_module_file%`) and `(digest := "…")` -/

ll_def_file allKindsMod "../strip/all-kinds.ll"
ll_def_file allKindsPinned "../strip/all-kinds.ll"
  (digest := "264abd757fa37fdc72784c0939f919cfd192e30999fcdaf51775c72ff025ed23")

example : allKindsMod = ll_module_file% "../strip/all-kinds.ll" := rfl
example : allKindsPinned = allKindsMod := rfl
example : allKindsPinned = ll_module_file% "../strip/all-kinds.ll"
    (digest := "264abd757fa37fdc72784c0939f919cfd192e30999fcdaf51775c72ff025ed23") := rfl
example : allKindsMod.funcs[0]? = some allKindsMod.f0 := allKindsMod.get_f0
#guard allKindsMod.labels_f0 == ["%entry", "%loop", "%exit"]
#guard !allKindsMod.aa.stmts.isEmpty

ll_def withDigest "
target datalayout = \"e-m:e-p270:32:32-p271:32:32-p272:64:64-i64:64-i128:128-f80:128-n8:16:32:64-S128\"
target triple = \"x86_64-unknown-linux-gnu\"
define i32 @main() {
  ret i32 0
}" (digest := "0425c7b861a8d1956c433a9ee2ba9d0148aa7ea451d243cad77da36e1b111a41")
example : withDigest = withTarget := rfl

/--
error: ll_def: verified digest mismatch: expected 0000, got 0425c7b861a8d1956c433a9ee2ba9d0148aa7ea451d243cad77da36e1b111a41
-/
#guard_msgs in
ll_def badDigest "
target datalayout = \"e-m:e-p270:32:32-p271:32:32-p272:64:64-i64:64-i128:128-f80:128-n8:16:32:64-S128\"
target triple = \"x86_64-unknown-linux-gnu\"
define i32 @main() {
  ret i32 0
}" (digest := "0000")

/--
error: ll_def_file (../strip/all-kinds.ll): verified digest mismatch: expected 0000, got 264abd757fa37fdc72784c0939f919cfd192e30999fcdaf51775c72ff025ed23
-/
#guard_msgs in
ll_def_file badFileDigest "../strip/all-kinds.ll" (digest := "0000")

-- A missing file is an error naming the path as written; the rest of the message is the
-- system's, with the resolved path, so only its start is checked. `elabCommand` logs the error
-- rather than throwing it; restoring the state drops it from the log.
open Lean Elab Command in
run_cmd do
  let s ← get
  elabCommand (← `(command| ll_def_file missingFile "../strip/does-not-exist.ll"))
  let errs ← ((← get).messages.toList.filter (·.severity == .error)).mapM (·.data.toString)
  set s
  unless errs.any (·.startsWith "ll_def_file: cannot read ../strip/does-not-exist.ll: ") do
    throwError "expected ll_def_file to fail on a missing file, got {errs}"

/-! ## Call-site `noalias` -/

def callNoalias := "
declare void @e(ptr)
define void @d(ptr %p) {
  ret void
}
define i32 @main() {
  %a = alloca i32
  call void @e(ptr noalias %a)
  ret i32 0
}
"
#guard errOf callNoalias == "function @main: block %0: instruction 1: unsupported noalias on a \
  call argument: the semantics does not check a call site's noalias (a violation is UB)"
-- A call to a definition, an `invoke`, an indirect call, a vector of pointers.
#guard (errOf "define void @d(ptr %p) {\n  ret void\n}\ndefine i32 @main() {\n  %a = alloca i32\n  call void @d(ptr noalias %a)\n  ret i32 0\n}\n").endsWith
  "unsupported noalias on a call argument: the semantics does not check a call site's noalias (a violation is UB)"
#guard ((errOf "declare void @e(ptr)\ndeclare i32 @__gxx_personality_v0(...)\ndefine i32 @main() personality ptr @__gxx_personality_v0 {\n  %a = alloca i32\n  invoke void @e(ptr noalias %a) to label %ok unwind label %lp\nok:\n  ret i32 0\nlp:\n  %l = landingpad { ptr, i32 } cleanup\n  ret i32 1\n}\n").splitOn
  "unsupported noalias on a call argument").length == 2
#guard ((errOf "define i32 @main(ptr %f) {\n  %a = alloca i32\n  call void %f(ptr noalias %a)\n  ret i32 0\n}\n").splitOn
  "unsupported noalias on a call argument").length == 2
#guard ((errOf "declare void @e(<2 x ptr>)\ndefine i32 @main(<2 x ptr> %v) {\n  call void @e(<2 x ptr> noalias %v)\n  ret i32 0\n}\n").splitOn
  "unsupported noalias on a call argument").length == 2
-- The same calls without `noalias` are accepted.
#guard wfOk (callNoalias.replace "ptr noalias %a" "ptr %a")
-- On an integer: invalid IR, rejected by the checker as before, not by the elaborator.
#guard errOf "declare void @f(i32)\ndefine i32 @main() {\n  call void @f(i32 noalias 0)\n  ret i32 0\n}\n" == ""
#guard !wfOk "declare void @f(i32)\ndefine i32 @main() {\n  call void @f(i32 noalias 0)\n  ret i32 0\n}\n"
-- Return values and definitions are unchanged: `malloc`'s `noalias` on its declaration and on the
-- call, and a definition's `noalias` parameter.
#guard wfOk "declare noalias ptr @malloc(i64)\ndefine i32 @main() {\n  %p = call noalias ptr @malloc(i64 4)\n  ret i32 0\n}\n"
#guard wfOk "define void @g(ptr noalias %p) {\n  ret void\n}\ndefine i32 @main() {\n  %a = alloca i32\n  call void @g(ptr %a)\n  ret i32 0\n}\n"
-- In unreachable code the call is skipped, as every unsupported construct there (`Elab.Dead`).
#guard wfOk "declare void @e(ptr)\ndefine i32 @main() {\n  ret i32 0\ndead:\n  %a = alloca i32\n  call void @e(ptr noalias %a)\n  ret i32 1\n}\n"

/-! ## `convergent`

A `convergent` call may synchronize with another thread, even without memory accesses (LangRef
c46feed:2206-2217, 2552-2554), which the environment does not model: rejected on a declaration,
also through an attribute group, and at every call site; dropped on a definition, whose body the
semantics runs. No corpus module carries it (0 of the `.ll` files under `corpus/`, `LLVM2Lean/Tests/`,
`bench/`). -/

#guard errOf "declare void @e() convergent\ndefine i32 @main() {\n  call void @e()\n  ret i32 0\n}\n" ==
  "declaration @e: unsupported attribute convergent on a declaration or a call to one: a \
  convergent call may synchronize with another thread, which the environment does not model"
#guard (errOf "declare void @e() #0\nattributes #0 = { convergent nounwind }\ndefine i32 @main() {\n  ret i32 0\n}\n").startsWith
  "declaration @e: unsupported attribute convergent"
#guard errOf "declare void @e()\ndefine i32 @main() {\n  call void @e() convergent\n  ret i32 0\n}\n" ==
  "function @main: block %0: instruction 0: unsupported attribute convergent on a call: a \
  convergent call may synchronize with another thread, which the semantics does not model"
#guard ((errOf "define void @d() {\n  ret void\n}\ndefine i32 @main() {\n  call void @d() convergent\n  ret i32 0\n}\n").splitOn
  "unsupported attribute convergent on a call").length == 2
#guard ((errOf "define i32 @main(ptr %f) {\n  call void %f() convergent\n  ret i32 0\n}\n").splitOn
  "unsupported attribute convergent on a call").length == 2
#guard wfOk "define void @d() convergent {\n  ret void\n}\ndefine i32 @main() {\n  call void @d()\n  ret i32 0\n}\n"

end LLVM2Lean.Tests.Frontend.Elab.ProofMode
