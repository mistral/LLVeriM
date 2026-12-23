import Interp

/-!
# Tests of `llvm2lean-run`'s proof options (`Interp.lean`)

* **The command line**: `--require-target`, `--require-no-alias-md` (anywhere, also after the
  files), `--emit-verified OUT`, `--assumptions`; at most one of the last two; without them the
  elaboration options are the default ones, so the default run is unchanged.
* **The proof modes on a run**: a rejected module is `unsupported` at stage `elab`, with the
  front end's message; the same module runs by default.
* **`--emit-verified`** (`emitVerified`): the digest is the SHA-256 of the text and
  `Frontend.verifiedDigest` of the source, the census counts what was stripped, the text runs
  exactly as the source (same record but for `file`) and passes `--require-no-alias-md`; the
  record carries the build recipe; the target is required (a source without one has no verified
  module), and so is passing the front end; numbered globals and functions that interleave
  print in an order `llvm-as` accepts. The `llvm-as`/`opt` side is `LLVM2Lean/Tests/InterpCli/emit.sh`.
* **`--assumptions`** (`assumptions`): the report of a module with a built-in `printf` and `puts`,
  an environment function, two global declarations; of a module without a target; of a module
  the front end rejects; `printfConvs`; the link-level facts (`linkReport`): `odr` definitions,
  declarations with a section, aliases, `SemanticInterposition`; a declaration's `!callback`;
  the definitions under a C library name (`libc_definitions`), and the `malloc` a swap for the
  library's `calloc` may reach and the definitions a call LLVM writes may reach, under
  `libc-replacement` (`libc_replacements`), and the module's own `strdup` and `strndup` that a
  recognised call reaches; a module whose `calloc` or `malloc` LLVM may reach by
  its own calls is `unsupported` (`X1` to `X3`, `X7`, `X10`);
  how each declaration runs (`declKind`: the thread library, the C++ runtime and its refused
  functions, a library name at another prototype, a built-in, a jump primitive) and a C library
  data symbol (`kinds`); the volatile accesses and the verdict `volatile` (`vols`); the calls of
  jump primitives with their assumptions (`jumpCalls`), and a run of a module that jumps
  (`jumps`).
-/

namespace LLVM2Lean.Tests.InterpCli.Proof

open LLVM2Lean FVM LLVM2Lean.IR LLVM2Lean.Interp LLVM2Lean.Frontend

/-- Run `src` as file `t.ll`. -/
def run (src : String) (eo : Elab.Options := {}) : Record := runFile 10000 "t.ll" src.toUTF8 .det eo

/-- A record's fields other than `file`. -/
def body (r : Record) : String := ((r.render.splitOn "\"mode\"").drop 1).foldl (· ++ ·) ""

def allKinds : String := include_str "../Frontend/strip/all-kinds.ll"
def noTarget : String := "define i32 @main() {\n  ret i32 0\n}\n"

/-! ## Capture permission reporting -/

#guard paramAttrNames { captures := ⟨.isNull, .none⟩ } == ["captures(address_is_null)"]
#guard paramAttrNames { captures := ⟨.none, .all⟩ } == ["captures(provenance)"]
#guard paramAttrNames { captures := ⟨.all, .read⟩ } == ["captures(address, read_provenance)"]
#guard paramAttrNames { captures := .all } == []

/-! ## The command line -/

#guard match parseArgs {} ["a.ll"] with
  | .ok c => c.elabOpts.requireTarget == false && c.elabOpts.noAliasMd == false &&
      (c.action matches .run) && c.files == #["a.ll"]
  | .error _ => false
#guard match parseArgs {} ["--require-target", "a.ll", "b.ll", "--require-no-alias-md"] with
  | .ok c => c.elabOpts.requireTarget && c.elabOpts.noAliasMd && c.files == #["a.ll", "b.ll"]
  | .error _ => false
#guard match parseArgs {} ["--fuel", "5", "--emit-verified", "o.ll", "a.ll"] with
  | .ok c => c.fuel == 5 && (match c.action with | .emit o => o == "o.ll" | _ => false) &&
      c.files == #["a.ll"]
  | .error _ => false
#guard match parseArgs {} ["--assumptions", "a.ll"] with
  | .ok c => (c.action matches .assumptions)
  | .error _ => false
#guard parseArgs {} ["--assumptions", "--emit-verified", "o.ll", "a.ll"] matches .error _
#guard parseArgs {} ["--emit-verified", "o.ll", "--assumptions", "a.ll"] matches .error _

/-! ## The proof modes on a run -/

#guard (run noTarget).verdict == "ret"
#guard let r := run noTarget { requireTarget := true }
  r.verdict == "unsupported" && r.stage == .elab &&
  r.detail == some "elaborate: unsupported module without a target datalayout: LLVM would read \
    it with its default layout, not x86-64's (--require-target)"
#guard (run allKinds).verdict == "ret" && (run allKinds).value.render == "1"
#guard let r := run allKinds { noAliasMd := true }
  r.verdict == "unsupported" && r.stage == .elab &&
  (r.detail.getD "").startsWith "elaborate: unsupported alias metadata (tbaa ×2"
#guard (run allKinds { requireTarget := true }).verdict == "ret"

/-! ## `--emit-verified` -/

#guard match emitVerified "t.ll" allKinds.toUTF8 with
  | .ok e =>
    e.sha256 == sha256Hex e.text.toUTF8 &&
    e.census == [("tbaa", 2), ("tbaa.struct", 1), ("alias.scope", 1), ("noalias", 1),
      ("llvm.access.group", 1), ("llvm.errno.tbaa", 1), ("llvm.loop.parallel_accesses", 2)] &&
    body (run e.text) == body (run allKinds) &&
    (run e.text { noAliasMd := true, requireTarget := true }).verdict == "ret"
  | .error _ => false
-- The digest is the one a proof file computes from the source text (`verifiedDigest`).
#guard match emitVerified "t.ll" allKinds.toUTF8, verifiedDigest allKinds with
  | .ok e, .ok d => e.sha256 == d
  | _, _ => false
-- The record names the output, the digest, and the build.
#guard match emitVerified "t.ll" allKinds.toUTF8 with
  | .ok e => (e.render "t.ll" "o.ll").startsWith
      s!"\{\"file\": \"t.ll\", \"emitted\": \"o.ll\", \"sha256\": \"{e.sha256}\", \"bytes\": " &&
    (e.render "t.ll" "o.ll").endsWith "\"build\": [\"llc -O2 -filetype=obj o.ll -o o.ll.o\", \
      \"clang --target=x86_64-unknown-linux-gnu -O2 -mllvm -enable-noalias-to-md-conversion=false \
      -mllvm -loop-version-annotate-no-alias=false -c o.ll -o o.ll.o\"]}"
  | .error _ => false
-- A module without alias metadata is printed with nothing stripped.
def withTarget : String := "target datalayout = \"e-m:e-p270:32:32-p271:32:32-p272:64:64-i64:64-i128:128-f80:128-n8:16:32:64-S128\"
target triple = \"x86_64-unknown-linux-gnu\"
" ++ noTarget
#guard match emitVerified "t.ll" withTarget.toUTF8 with
  | .ok e => e.census.all (·.2 == 0) && body (run e.text) == body (run withTarget)
  | .error _ => false
-- The target is required, whatever the options: a proof artefact without one would be compiled
-- for the host. `noAliasMd` does not apply to the source (the text is what it constrains).
#guard [{}, { requireTarget := true }].all fun (eo : Elab.Options) =>
  match emitVerified "t.ll" noTarget.toUTF8 eo with
  | .error r => r.verdict == "unsupported" && r.stage == .elab &&
      (r.detail.getD "").startsWith "elaborate: unsupported module without a target datalayout"
  | .ok _ => false
-- Numbered global values of different kinds, interleaved (`@0` a function, `@1` a global):
-- printed in number order, so the text parses (`Raw.mergeNumbered`).
def numbered : String := withTarget.replace "define i32 @main() {\n  ret i32 0\n}\n"
  "define internal i32 @0() {\n  ret i32 3\n}\n@1 = internal global i32 4
define i32 @main() {\n  %a = call i32 @0()\n  %b = load i32, ptr @1\n  %c = add i32 %a, %b\n  ret i32 %c\n}\n"
#guard (run numbered).value.render == "7"
#guard match emitVerified "t.ll" numbered.toUTF8 with
  | .ok e => body (run e.text) == body (run numbered) &&
      (((e.text.splitOn "define internal i32 @0()").headD "").splitOn "@1 = ").length == 1
  | .error _ => false
#guard (emitVerified "t.ll" allKinds.toUTF8 { noAliasMd := true }) matches .ok _
-- No verified module for a source the front end rejects.
#guard match emitVerified "t.ll" "define i32 @main() {\n  ret i32 %y\n}\n".toUTF8 with
  | .error r => r.verdict == "unsupported" && r.stage == .elab
  | .ok _ => false

/-! ## `--assumptions` -/

def withCalls : String := "target datalayout = \"e-m:e-p270:32:32-p271:32:32-p272:64:64-i64:64-i128:128-f80:128-n8:16:32:64-S128\"
target triple = \"x86_64-unknown-linux-gnu\"
@.str = private unnamed_addr constant [7 x i8] c\"%d %s\\0A\\00\", align 1
@.s2 = private unnamed_addr constant [3 x i8] c\"hi\\00\", align 1
@.s3 = private unnamed_addr constant [4 x i8] c\"%%c\\00\", align 1
@ext = external global [4 x i32], align 4
@extc = external constant i64
declare i32 @printf(ptr noundef, ...)
declare i32 @puts(ptr noundef captures(none)) nofree nounwind
declare noundef i32 @get(ptr noundef captures(none)) memory(argmem: read) nounwind willreturn
define i32 @main() {
  %x = load i32, ptr @ext
  %n = call i32 @get(ptr @extc)
  %r = call i32 (ptr, ...) @printf(ptr @.str, i32 %x, ptr @.s2)
  %r2 = call i32 (ptr, ...) @printf(ptr @.s3, i32 65)
  %q = call i32 @puts(ptr @.s2)
  ret i32 0
}
"

/-- The report, rendered. -/
def report (src : String) (eo : Elab.Options := {}) : String :=
  (assumptions "t.ll" src.toUTF8 eo).render

/-- The report contains `frag`. -/
def has (src frag : String) (eo : Elab.Options := {}) : Bool :=
  ((report src eo).splitOn frag).length > 1

#guard has withCalls "\"target\": {\"datalayout\": \"e-m:e-p270:32:32-p271:32:32-p272:64:64-i64:64-i128:128-f80:128-n8:16:32:64-S128\", \"triple\": \"x86_64-unknown-linux-gnu\", \"datalayout_defaulted\": false, \"triple_defaulted\": false, \"proof_target\": true, \"address_bound\": 140737488355328}"
#guard has withCalls "\"verdict\": \"ok\""
#guard has withCalls "{\"name\": \"printf\", \"kind\": \"builtin\", \"varargs\": true, \"callback\": false, \"attrs\": [], \"ret_attrs\": [], \"param_attrs\": [[\"noundef\"]]}"
#guard has withCalls "{\"name\": \"get\", \"kind\": \"environment\", \"varargs\": false, \"callback\": false, \"attrs\": [\"nounwind\", \"willreturn\", \"memory(none, argmem: read)\"], \"ret_attrs\": [\"noundef\"], \"param_attrs\": [[\"noundef\", \"captures(none)\"]]}"
#guard has withCalls "\"globals\": [{\"name\": \"ext\", \"size\": 16, \"align\": 4, \"constant\": false, \"library_data\": false}, {\"name\": \"extc\", \"size\": 8, \"align\": 8, \"constant\": true, \"library_data\": false}]"
-- One entry per call that has an assumption: `%d %s` both, `puts` the string one; `%%c` prints a
-- literal `%c`, so its call has none and no entry.
#guard has withCalls "\"c_calls\": [{\"callee\": \"printf\", \"format_conversions\": \"ds\", \"assumptions\": [\"format-signedness\", \"string-subobject\"]}, {\"callee\": \"puts\", \"format_conversions\": null, \"assumptions\": [\"string-subobject\"]}]"
#guard has withCalls "\"c_assumptions\": {\"format-signedness\": \"an integer argument has the C type"
-- The alias metadata and the scope declarations of `all-kinds.ll`.
#guard has allKinds "\"alias_metadata\": {\"tbaa\": 2, \"tbaa.struct\": 1, \"alias.scope\": 1, \"noalias\": 1, \"llvm.access.group\": 1, \"llvm.errno.tbaa\": 1, \"llvm.loop.parallel_accesses\": 2}, \"alias_metadata_dropped\": true, \"noalias_scope_decls\": 1"
-- A module without a target: both defaulted, not a proof target.
#guard has noTarget "\"target\": {\"datalayout\": null, \"triple\": null, \"datalayout_defaulted\": true, \"triple_defaulted\": true, \"proof_target\": false, \"address_bound\": 140737488355328}"
-- A rejection keeps what the raw module shows, with the stage and the message.
#guard has noTarget "\"verdict\": \"unsupported\", \"stage\": \"elab\", \"detail\": \"elaborate: unsupported module without a target datalayout" { requireTarget := true }
#guard has "define i32 @main() {\n  ret i32 %y\n}\n" "\"stage\": \"elab\""
#guard has "define i32 @main() {\n" "\"verdict\": \"unsupported\", \"stage\": \"parse\""

/-! ## `--assumptions`: how each declaration runs, library data, volatile accesses -/

-- The thread library (run by the interpreter's pool), the C++ runtime's refused exit functions,
-- a library name at another prototype, and a C library data symbol.
def kinds : String := withTarget.replace "define i32 @main() {\n  ret i32 0\n}\n"
  "@stdout = external global ptr
declare i32 @pthread_create(ptr, ptr, ptr, ptr)
declare i32 @__cxa_guard_acquire(ptr)
declare i32 @__cxa_thread_atexit(ptr, ptr, ptr)
declare void @pthread_exit(i32)
declare void @__assert_fail(ptr, ptr, i32, ptr)
declare i32 @__cxa_atexit(ptr, ptr, ptr)
declare i32 @save_ctx(ptr) returns_twice
declare i32 @_setjmp(ptr) returns_twice
declare void @longjmp(ptr, i32) noreturn
define i32 @main() {\n  ret i32 0\n}\n"
-- Every thread-library function is a library name, so the sequential reference semantics refuses
-- what the pool runs (`ThreadFn`; `LLVM2Lean/Tests/IR/Sem/Env.lean` checks the other tables).
#guard ThreadFn.all.length == 17 && ThreadFn.all.all (StdLib.isName ·.name)
#guard has kinds "{\"name\": \"pthread_create\", \"kind\": \"thread-library\","
#guard has kinds "{\"name\": \"__cxa_guard_acquire\", \"kind\": \"thread-library\","
#guard has kinds "{\"name\": \"__cxa_thread_atexit\", \"kind\": \"runtime-unsupported\","
#guard has kinds "{\"name\": \"pthread_exit\", \"kind\": \"stdlib-unsupported\","
#guard has kinds "{\"name\": \"__assert_fail\", \"kind\": \"builtin\","
-- A declaration that may return twice is refused before it runs (`Callee.resolve`, `exitStep`).
#guard has kinds "{\"name\": \"save_ctx\", \"kind\": \"returns-twice-unsupported\","
-- A jump primitive is `jump`, `returns_twice` or not (`Sjlj.primOf`): the jump semantics runs it.
#guard has kinds "{\"name\": \"_setjmp\", \"kind\": \"jump\","
#guard has kinds "{\"name\": \"longjmp\", \"kind\": \"jump\","
-- A modelled C++ runtime function is `runtime`, though its name is a library name too (`__cxa_`):
-- `envStep` runs it before the library-name check, and `declKind` follows that order.
#guard has kinds "{\"name\": \"__cxa_atexit\", \"kind\": \"runtime\","
#guard has kinds "{\"name\": \"stdout\", \"size\": 8, \"align\": 8, \"constant\": false, \"library_data\": true}"
#guard has kinds "\"verdict\": \"ok\""
#guard has kinds "\"volatile_accesses\": [], \"volatile_note\": null"
-- A volatile access, which the semantics refuses or runs as an ordinary one, is reported, and the
-- verdict is no longer `ok`. Not volatile: a `memset` whose `isvolatile` is false, a `cmpxchg
-- weak` (the flag beside `volatile`).
def vols : String := withTarget.replace "define i32 @main() {\n  ret i32 0\n}\n"
  "@g = global i32 0
@h = global i32 0
declare void @llvm.memset.p0.i64(ptr, i8, i64, i1)
declare void @llvm.memcpy.p0.p0.i64(ptr, ptr, i64, i1)
define i32 @main() {
  %x = load volatile i32, ptr @g
  store volatile i32 1, ptr @g
  call void @llvm.memset.p0.i64(ptr @g, i8 0, i64 4, i1 true)
  call void @llvm.memset.p0.i64(ptr @g, i8 0, i64 4, i1 false)
  %c = cmpxchg volatile ptr @g, i32 0, i32 1 seq_cst seq_cst
  %w = cmpxchg weak ptr @g, i32 0, i32 1 seq_cst seq_cst
  %r = atomicrmw volatile add ptr @g, i32 1 seq_cst
  call void @llvm.memcpy.p0.p0.i64(ptr @h, ptr @g, i64 4, i1 true)
  ret i32 %x\n}\n"
#guard has vols "\"verdict\": \"volatile\""
-- No declaration of `vols` runs as an environment frame: no `external-threads` assumption, and no
-- `fp-default-env` (no floating-point operation); the stack's is every module's.
#guard has vols "\"external_threads\": [], \"env_assumptions\": {\"stack-size\": \"the stack never runs out"
-- A global definition without `align` gets LLVM's preferred alignment (`global_alignment`); no
-- definition has a C library name.
#guard has vols "\"global_alignment\": [{\"name\": \"g\", \"align\": 4}"
#guard has vols "\"libc_definitions\": []"

/-! ### The module-level labels, positively -/

/-- `withTarget` with `body` in place of its `main`. -/
def withBody (body : String) : String :=
  withTarget.replace "define i32 @main() {\n  ret i32 0\n}\n" body

-- A built-in declared (called directly or not): `errno-on-failure-only`.
#guard has withCalls "\"errno-on-failure-only\": \"a built-in writes errno only on the failure paths"
-- A floating-point operation: `fp-default-env`.
#guard has (withBody "define double @main2(double %x) {\n  %y = fadd double %x, 1.0\n  ret double %y\n}\n")
  "\"fp-default-env\": \"the floating-point environment stays the default one"
-- A C++ runtime function the semantics runs: `cxx-runtime-effects` (the Itanium C++ ABI's effects).
-- Under `nosync`, in a module that may run another thread, such a call is `unsupported` when it
-- runs (`Libc.runtimePending`), as a built-in's is (`Libc.pending`): no label for it.
#guard has (withBody "declare ptr @__cxa_allocate_exception(i64)\ndeclare void @run_pool(ptr)\ndefine void @w() nosync {\n  %p = call ptr @__cxa_allocate_exception(i64 4)\n  ret void\n}\ndefine i32 @main() {\n  call void @run_pool(ptr @w)\n  ret i32 0\n}\n")
  "\"cxx-runtime-effects\": \"the C++ runtime functions the semantics runs"
#guard !has (withBody "declare ptr @__cxa_allocate_exception(i64)\ndeclare void @run_pool(ptr)\ndefine void @w() nosync {\n  %p = call ptr @__cxa_allocate_exception(i64 4)\n  ret void\n}\ndefine i32 @main() {\n  call void @run_pool(ptr @w)\n  ret i32 0\n}\n")
  "runtime-nosync"
#guard !has (withBody "declare ptr @malloc(i64)\ndeclare void @run_pool(ptr)\ndefine void @w() nosync {\n  %p = call ptr @malloc(i64 4)\n  ret void\n}\ndefine i32 @main() {\n  call void @run_pool(ptr @w)\n  ret i32 0\n}\n")
  "cxx-runtime-effects"
-- A replaceable C++ allocation function the module defines: `cxx-replacement`.
#guard has (withBody "declare ptr @malloc(i64)\ndefine ptr @_Znwm(i64 %n) {\n  %p = call ptr @malloc(i64 %n)\n  ret ptr %p\n}\ndefine i32 @main() {\n  ret i32 0\n}\n")
  "\"cxx-replacement\": \"a definition of a replaceable C++ allocation function"
#guard !has (withBody "declare ptr @_Znwm(i64)\ndefine i32 @main() {\n  %p = call ptr @_Znwm(i64 4)\n  ret i32 0\n}\n")
  "cxx-replacement"
-- A definition of `malloc` that DSE's swap for the library's `calloc` may reach (a caller of
-- `malloc`, `calloc` a name LLVM can emit): `libc-replacement`, the name under `libc_replacements`
-- and not under `libc_definitions`; a replaceable C++ allocation function is not one.
def libcRepl : String := withBody <|
  "define ptr @malloc(i64 %n) {\n  ret ptr null\n}\n" ++
  "define i32 @main() {\n  %p = call ptr @malloc(i64 4)\n  ret i32 0\n}\n"
#guard has libcRepl
  "\"libc-replacement\": \"the module's definitions of other C library functions a call LLVM writes"
#guard has libcRepl "\"libc_definitions\": [], \"libc_replacements\": [\"malloc\"]"
-- The module's own `strdup` that a recognised call reaches: `libc-replacement`, the name under
-- `libc_replacements` and not under `libc_definitions` (LLVM treats it as an allocator).
def strdupCalled : String := withBody <|
  "define ptr @strdup(ptr %s) {\n  ret ptr %s\n}\n" ++
  "define i32 @main() {\n  %p = call ptr @strdup(ptr null)\n  ret i32 0\n}\n"
#guard has strdupCalled "\"libc_definitions\": [], \"libc_replacements\": [\"strdup\"]"
#guard has strdupCalled "\"libc-replacement\": "
-- The other definitions under these names run exactly: no label, listed under `libc_definitions`
-- (a `strdup` that is never called; an alias under `strndup` over a local function that no pass
-- may make the library's).
#guard has (withBody <|
    "define ptr @strdup(ptr %s) {\n  ret ptr %s\n}\n" ++
    "define i32 @main() {\n  ret i32 0\n}\n")
  "\"libc_definitions\": [\"strdup\"], \"libc_replacements\": []"
#guard !has (withBody <|
    "define ptr @strdup(ptr %s) {\n  ret ptr %s\n}\n" ++
    "define i32 @main() {\n  ret i32 0\n}\n")
  "\"libc-replacement\": "
#guard !has (withBody <|
    "define internal ptr @impl(i64 %n) {\n  ret ptr null\n}\n" ++
    "@strndup = alias ptr (i64), ptr @impl\ndefine i32 @main() {\n  ret i32 0\n}\n")
  "\"libc-replacement\": "
-- A `calloc` definition and a call of `malloc` (`X1`): refused.
#guard let r := run (withBody <|
    "define ptr @calloc(i64 %n, i64 %s) {\n  ret ptr null\n}\ndeclare ptr @malloc(i64)\n" ++
    "define i32 @main() {\n  %p = call ptr @malloc(i64 4)\n  ret i32 0\n}\n")
  r.verdict == "unsupported" && r.stage == .elab &&
    (r.detail.getD "").startsWith "elaborate: unsupported X1"
#guard !has (withBody <|
    "declare ptr @malloc(i64)\ndefine ptr @_Znwm(i64 %n) {\n  %p = call ptr @malloc(i64 %n)\n" ++
    "  ret ptr %p\n}\ndefine i32 @main() {\n  ret i32 0\n}\n")
  "\"libc-replacement\": "
-- A definition of `puts` that LLVM's rewrite of `printf("hi\n")` reaches: under
-- `libc_replacements` (`Elab.libcEmitted`); where `main` is `"no-builtin-puts"`, LLVM writes no
-- such call, and the definition is under `libc_definitions`.
def putsRoute (attrs : String) : String := withBody <|
  "@s = constant [4 x i8] c\"hi\\0A\\00\"\ndeclare i32 @printf(ptr, ...)\n" ++
  "define i32 @puts(ptr %p) {\n  ret i32 0\n}\n" ++
  s!"define i32 @main(){attrs} \{\n  %r = call i32 (ptr, ...) @printf(ptr @s)\n  ret i32 0\n}\n"
#guard has (putsRoute "") "\"libc_definitions\": [], \"libc_replacements\": [\"puts\"]"
#guard has (putsRoute "") "\"libc-replacement\": "
#guard has (putsRoute " \"no-builtin-puts\"")
  "\"libc_definitions\": [\"puts\"], \"libc_replacements\": []"
-- `printf` passed as a function pointer: its labels as for a format that is not a constant.
#guard has (withBody "declare i32 @printf(ptr, ...)\ndeclare void @run_pool(ptr)\ndefine i32 @main() {\n  call void @run_pool(ptr @printf)\n  ret i32 0\n}\n")
  "{\"callee\": \"printf\", \"format_conversions\": null, \"assumptions\": [\"format-signedness\", \"string-subobject\", \"fp-default-env\", \"printf-pointer-form\"]}"
-- A definition under a C library name that is not a built-in's: `libc_definitions`; a C++ name is
-- not one.
#guard has (withBody "define void @qsort(ptr %b, i64 %n, i64 %s, ptr %c) {\n  ret void\n}\ndefine void @_ZNSt6vectorIiE5clearEv(ptr %t) {\n  ret void\n}\ndefine i32 @main() {\n  ret i32 0\n}\n")
  "\"libc_definitions\": [\"qsort\"]"
-- By source library (the generator's tags, `StdLib.isCName`): a name under a C family's prefix is
-- one (`pthread_`, POSIX's); a runtime's name is not, exported (libgcc's `__udivti3`, the
-- unwinder's `_Unwind_Resume`) or under a runtime prefix (`__atomic_`, `__cxa_`).
#guard has (withBody "define void @pthread_frob(ptr %p) {\n  ret void\n}\ndefine i128 @__udivti3(i128 %a, i128 %b) {\n  ret i128 0\n}\ndefine void @_Unwind_Resume(ptr %e) {\n  ret void\n}\ndefine void @__atomic_frob(ptr %p) {\n  ret void\n}\ndefine void @__cxa_frob(ptr %p) {\n  ret void\n}\ndefine i32 @main() {\n  ret i32 0\n}\n")
  "\"libc_definitions\": [\"pthread_frob\"]"
-- With an environment frame, the module takes the assumption that the function starts no thread
-- running its code or touching memory the module can reach (`external-threads`), with or without a
-- volatile access; a `nocallback` declaration given `@g` is listed, a refused library name
-- (`clone`) is not.
def extThreads : String := withTarget.replace "define i32 @main() {\n  ret i32 0\n}\n"
  "@g = global i32 0
declare void @run_pool(ptr)
declare void @log_it(ptr) nocallback
declare i32 @clone(ptr, ptr, i32, ptr)
define void @work(ptr %p) {\n  ret void\n}
define i32 @main() {
  call void @run_pool(ptr @work)
  call void @log_it(ptr @g)
  %x = load volatile i32, ptr @g
  ret i32 %x\n}\n"
/-- The report's list under `external_threads`, then the start of its note. -/
def extList (names : List String) : String :=
  "\"external_threads\": [" ++ ", ".intercalate (names.map (s!"\"{·}\"")) ++
    "], \"env_assumptions\": {\"external-threads\": "
#guard has extThreads (extList ["run_pool", "log_it"] ++
  "\"an external function the semantics runs as an environment frame")
#guard has (extThreads.replace "load volatile" "load") (extList ["run_pool", "log_it"])
#guard has extThreads
  "touches memory the module can reach (escaped or passed) outside an environment step"
-- `withCalls`' `get` (an environment frame, no volatile access) is listed too.
#guard has withCalls "\"external_threads\": [\"get\"], \"env_assumptions\": {\"external-threads\": "
-- A library whose worker thread writes the memory it was given (`lli` with such a library answers
-- 1): the semantics, which lets the environment write only at its own steps, answers 0, under the
-- assumption, which lists `start_worker`. A `nocallback` declaration given no pointer is listed
-- too: an environment step reaches the escaped blocks and those it can name, such as `@flag`.
def worker : String := withBody "@flag = dso_local global i32 0, align 4
declare void @start_worker(ptr)
declare i64 @ticks() nocallback
define i32 @main() {
entry:
  call void @start_worker(ptr @flag)
  %t = call i64 @ticks()
  store atomic i32 0, ptr @flag monotonic, align 4
  br label %loop
loop:
  %i = phi i64 [ 0, %entry ], [ %i1, %cont ]
  %v = load atomic i32, ptr @flag monotonic, align 4
  %z = icmp eq i32 %v, 0
  br i1 %z, label %cont, label %seen
cont:
  %i1 = add i64 %i, 1
  %done = icmp eq i64 %i1, 100
  br i1 %done, label %unseen, label %loop
seen:
  ret i32 1
unseen:
  ret i32 0
}
"
#guard (run worker).verdict == "ret" && (run worker).value.render == "0"
#guard has worker (extList ["start_worker", "ticks"])
-- No environment frame, no assumption: a built-in and a refused thread starter are not listed.
#guard has (withBody ("declare i64 @strlen(ptr)\ndeclare i32 @clone(ptr, ptr, i32, ptr)\n" ++
    "define i32 @main() {\n  %n = call i64 @strlen(ptr null)\n  ret i32 0\n}\n"))
  "\"external_threads\": [], \"env_assumptions\": {\"stack-size\": "
#guard has vols "\"volatile_accesses\": [{\"function\": \"main\", \"access\": \"load\"}, {\"function\": \"main\", \"access\": \"store\"}, {\"function\": \"main\", \"access\": \"llvm.memset\"}, {\"function\": \"main\", \"access\": \"cmpxchg\"}, {\"function\": \"main\", \"access\": \"atomicrmw\"}, {\"function\": \"main\", \"access\": \"llvm.memcpy\"}], \"volatile_note\": \"a volatile access is either outside"

-- A use of a built-in whose C library or C++ runtime meaning LangRef does not fix takes the
-- assumption that the function linked under the name is the C library's (`library-linked`), and is
-- listed (`libraryLinkedUses`): a call LLVM does not recognise (`nobuiltin` on the declaration or
-- the call site, a `"no-builtins"` or `"no-builtin-<name>"` caller), an indirect call through
-- the declaration's address, any call of `operator new`/`delete`. A recognised call
-- (`builtin` at the call site) takes none.
def unrecLib (site caller : String) (decl : String := " nobuiltin") : String :=
  withTarget.replace "define i32 @main() {\n  ret i32 0\n}\n"
    s!"declare ptr @memset(ptr, i32, i64){decl}
define i32 @main(){caller} \{
  %a = alloca i32
  %r = call ptr @memset(ptr %a, i32 0, i64 4){site}
  ret i32 0\n}\n"
#guard has (unrecLib "" "") "\"library-linked\": \"a function linked under a C library name"
#guard has (unrecLib "" "") "\"library_linked_uses\": [{\"function\": \"main\", \"callee\": \"memset\", \"reason\": \"nobuiltin, and the call site is not builtin\"}]"
#guard !has (unrecLib " builtin" "") "\"library-linked\""
#guard has (unrecLib " builtin" "") "\"library_linked_uses\": []"
#guard has (unrecLib " builtin" " \"no-builtins\"") "\"reason\": \"the caller is \\\"no-builtins\\\"\""
#guard has (unrecLib "" " \"no-builtin-memset\"" "") "\"reason\": \"the caller is \\\"no-builtin-memset\\\"\""
#guard !has (unrecLib "" " \"no-builtin-memcpy\"" "") "\"library-linked\""
#guard has (unrecLib "" " \"no-builtin-memcpy\"" "") "\"library_linked_uses\": []"
#guard has (unrecLib " nobuiltin" "" "") "\"callee\": \"memset\", \"reason\": \"nobuiltin, and the call site is not builtin\""
-- A `nobuiltin` declaration that is not a built-in (another prototype) is an environment frame.
#guard has ((unrecLib "" "").replace "i32 0, i64 4" "i32 0, i32 4" |>.replace "(ptr, i32, i64)" "(ptr, i32, i32)")
  "\"library_linked_uses\": []"
-- An indirect call that may reach `memset`: its address is stored.
#guard has (withTarget.replace "define i32 @main() {\n  ret i32 0\n}\n"
    "@fp = global ptr @memset
declare ptr @memset(ptr, i32, i64)
define i32 @main() {
  ret i32 0\n}\n")
  "\"library_linked_uses\": [{\"function\": \"\", \"callee\": \"memset\", \"reason\": \"its address is taken"
-- A recognised `operator new` (Clang's `builtin` new-expression) and its `operator delete`.
#guard has (withTarget.replace "define i32 @main() {\n  ret i32 0\n}\n"
    "declare ptr @_Znwm(i64) nobuiltin
declare void @_ZdlPv(ptr) nobuiltin
define i32 @main() {
  %p = call ptr @_Znwm(i64 4) builtin
  call void @_ZdlPv(ptr %p) builtin
  ret i32 0\n}\n")
  "\"library_linked_uses\": [{\"function\": \"main\", \"callee\": \"_Znwm\", \"reason\": \"a replaceable C++ allocation function\"}, {\"function\": \"main\", \"callee\": \"_ZdlPv\", \"reason\": \"a replaceable C++ allocation function\"}]"

-- An indirect call while a built-in is declared: the environment can name the declaration and hand
-- its address to the module, so the indirect call may reach the built-in.
#guard has (withTarget.replace "define i32 @main() {\n  ret i32 0\n}\n"
    "declare ptr @memset(ptr, i32, i64)
declare ptr @get()
define i32 @main() {
  %a = alloca i32
  %r = call ptr @memset(ptr %a, i32 0, i64 4)
  %f = call ptr @get()
  call void %f()
  ret i32 0\n}\n")
  "{\"function\": \"\", \"callee\": \"memset\", \"reason\": \"the environment may pass its address"
-- A module with an environment frame takes the assumption that the environment never jumps
-- non-locally (`no-nonlocal-jump`); one whose declarations are all built-ins
-- does not.
#guard has extThreads "\"no-nonlocal-jump\": \"an external function the semantics runs as an environment frame is assumed never to transfer control non-locally"
#guard has withCalls "\"no-nonlocal-jump\": "
#guard !has (unrecLib " builtin" "") "no-nonlocal-jump"

/-! ## The link-level facts (`linkReport`) -/

def linked : String := withTarget.replace "define i32 @main() {\n  ret i32 0\n}\n" "@k = linkonce_odr global i32 3
@w = weak_odr constant i32 1
@sec = external global i32, section \".mysec\"
@g = global i32 7
@a = weak alias i32, ptr @g
@u = unnamed_addr alias i32, ptr @g
define linkonce_odr i32 @f() {\n  ret i32 2\n}
declare i32 @e() section \".text.e\"
declare !callback !0 void @broker(ptr, ptr)
define i32 @main() {\n  %x = load i32, ptr @k\n  ret i32 %x\n}
!0 = !{!1}\n!1 = !{i64 0, i64 1, i1 false}
"

#guard has linked "\"link\": {\"odr_definitions\": [\"k\", \"w\", \"f\"], \"declaration_sections\": [{\"name\": \"sec\", \"section\": \".mysec\"}, {\"name\": \"e\", \"section\": \".text.e\"}], \"aliases\": [{\"name\": \"a\", \"ifunc\": false, \"linkage\": \"weak\", \"aliasee\": \"@g\", \"unnamed_addr\": false}, {\"name\": \"u\", \"ifunc\": false, \"linkage\": null, \"aliasee\": \"@g\", \"unnamed_addr\": true}], \"semantic_interposition\": false, \"interposable_definitions\": [], \"notes\": {\"odr_definitions\": "
#guard has linked "\"declaration_sections\": \"a declaration placed in a section"
#guard has linked "\"aliases\": \"an alias denotes its aliasee"
-- The aliases are not used, so the module elaborates; the declaration's `!callback` is reported.
#guard has linked "\"verdict\": \"ok\""
#guard has linked "{\"name\": \"broker\", \"kind\": \"environment\", \"varargs\": false, \"callback\": true,"
#guard has linked "{\"name\": \"e\", \"kind\": \"environment\", \"varargs\": false, \"callback\": false,"
-- `SemanticInterposition`: the definitions that are not `dso_local` (private/internal ones are).
def interposed : String := withTarget.replace "define i32 @main() {\n  ret i32 0\n}\n"
  "define i32 @f() {\n  ret i32 1\n}\ndefine internal i32 @h() {\n  ret i32 1\n}
define dso_local i32 @main() {\n  %r = call i32 @f()\n  ret i32 %r\n}
!llvm.module.flags = !{!0}\n!0 = !{i32 1, !\"SemanticInterposition\", i32 1}\n"
#guard has interposed "\"semantic_interposition\": true, \"interposable_definitions\": [\"f\"], \"notes\": {\"interposable_definitions\": \"under the SemanticInterposition module flag"
#guard (run interposed).value.render == "1"
-- Without the flag, none: `dso_local` or not, the definition is the one that runs.
#guard has (interposed.replace "SemanticInterposition" "Other") "\"semantic_interposition\": false, \"interposable_definitions\": [], \"notes\": {}"

-- ABI attributes are reported with the others (the semantics compares them across a call).
#guard has "declare void @z(i8 zeroext, i32 inreg)\ndefine i32 @main() {\n  ret i32 0\n}\n"
  "\"param_attrs\": [[\"zeroext\"], [\"inreg\"]]"

/-! ## `printf` conversions -/

#guard printfConvs "%d %s\n".toList == ['d', 's']
#guard printfConvs "%%d %-08.3lx %lld %c %d".toList == ['x', 'd', 'c']
#guard printfConvs "no conversion".toList == []
#guard printfConvs "%".toList == []
-- `printf("%u\n", i32 -1)` is defined in the IR, which has no signedness; that the C source passed
-- an `unsigned int` is the call's assumption `format-signedness`.
#guard cAssumptions .printf (some ['u']) == ["format-signedness"]
#guard has "@f = private constant [4 x i8] c\"%u\\0A\\00\"\ndeclare i32 @printf(ptr, ...)\ndefine i32 @main() {\n  %r = call i32 (ptr, ...) @printf(ptr @f, i32 -1)\n  ret i32 0\n}\n"
  "{\"callee\": \"printf\", \"format_conversions\": \"u\", \"assumptions\": [\"format-signedness\"]}"
-- `%c` reads an `int` (C17 7.21.6.1p8): `printf("%c", 3000000065u)` is UB in C and its IR call,
-- with `i32 -1294967231`, prints `A`; the same assumption carries the verdict back.
#guard cAssumptions .printf (some ['c']) == ["format-signedness"]
#guard cAssumptions .printf none ==
  ["format-signedness", "string-subobject", "fp-default-env", "printf-pointer-form"]
#guard cAssumptions .printf (some ['f']) == ["fp-default-env"]
#guard cAssumptions .printf (some ['p']) == ["printf-pointer-form"]
#guard cAssumptions .strlen none == ["string-subobject"]
#guard cAssumptions .assertFail none == ["string-subobject"]
#guard cAssumptions .malloc none == []
#guard cAssumptions (.math .sqrt .double) none == ["fp-default-env"]
#guard cAssumptions (.math .fabs .double) none == []
#guard cAssumptions (.math (.toIntegral .roundeven) .float) none == ["roundeven-c23"]
#guard cAssumptions (.env .getenv) none == ["string-subobject"]
#guard cAssumptions (.env .secureGetenv) none == ["string-subobject", "start-not-secure"]
#guard cAssumptions (.math (.toIntegral .round) .double) none == []
#guard cAssumptions .realloc none == ["realloc-zero-frees"]
#guard cAssumptions .free none == []
#guard [Libc.Fn.delete, .deleteArr, .deleteSized, .deleteArrSized].all
  (cAssumptions · none == ["cxx-deallocation"])
-- The labels of a module's calls, with their notes.
#guard has (withBody "declare ptr @malloc(i64)\ndeclare ptr @realloc(ptr, i64)\ndeclare void @_ZdlPv(ptr)\ndeclare double @roundeven(double)\ndefine i32 @main() {\n  %p = call ptr @malloc(i64 4)\n  %q = call ptr @realloc(ptr %p, i64 8)\n  call void @_ZdlPv(ptr null)\n  %r = call double @roundeven(double 2.5)\n  ret i32 0\n}\n")
  "\"c_calls\": [{\"callee\": \"realloc\", \"format_conversions\": null, \"assumptions\": [\"realloc-zero-frees\"]}, {\"callee\": \"_ZdlPv\", \"format_conversions\": null, \"assumptions\": [\"cxx-deallocation\"]}, {\"callee\": \"roundeven\", \"format_conversions\": null, \"assumptions\": [\"roundeven-c23\"]}]"

-- The allocator facts an external declaration's result rests on (`IR.envResult`) are reported.
#guard fnAttrNames { allocZeroed := true, allocSize := some (0, none), allocFamily := some "malloc" } ==
  ["allockind(\"alloc,zeroed\")", "allocsize(0)", "\"alloc-family\"=\"malloc\""]
#guard fnAttrNames { allocRealloc := true, allocSize := some (1, some 2) } ==
  ["allockind(\"realloc\")", "allocsize(1, 2)"]

/-! ## Non-local jumps -/

-- A `setjmp` in a function without `optnone` takes `setjmp-locals` beside `setjmp-context` and
-- `setjmp-vm-scope`; one in an `optnone` function does not. A `longjmp` takes
-- `cxx-longjmp-destructors` only in a module that declares a C++ runtime function.
def jumps (opt : String) (cxx : String := "") : String :=
  withTarget.replace "define i32 @main() {\n  ret i32 0\n}\n" (cxx ++ "declare i32 @_setjmp(ptr) returns_twice
declare void @longjmp(ptr, i32) noreturn
define void @jumper(ptr %b) {
  call void @longjmp(ptr %b, i32 7)
  unreachable
}
define i32 @main() " ++ opt ++ " {
entry:
  %b = alloca [200 x i8]
  %r = call i32 @_setjmp(ptr %b) returns_twice
  %z = icmp eq i32 %r, 0
  br i1 %z, label %first, label %second
first:
  call void @jumper(ptr %b)
  unreachable
second:
  ret i32 %r
}
")
#guard has (jumps "") "{\"callee\": \"_setjmp\", \"format_conversions\": null, \"assumptions\": [\"setjmp-context\", \"setjmp-vm-scope\", \"setjmp-locals\"]}"
#guard has (jumps "") "\"setjmp-locals\": \"a non-volatile local object"
#guard !has (jumps "") "\"callee\": \"longjmp\""
#guard has (jumps "noinline optnone") "\"assumptions\": [\"setjmp-context\", \"setjmp-vm-scope\"]}"
#guard !has (jumps "noinline optnone") "\"setjmp-locals\""
#guard has (jumps "" "declare ptr @__cxa_allocate_exception(i64)\n") "{\"callee\": \"longjmp\", \"format_conversions\": null, \"assumptions\": [\"cxx-longjmp-destructors\"]}"
-- The run: the jump machine, by default (exact) and relaxed alike; the jump lands with its value.
#guard (run (jumps "")).verdict == "ret" && (run (jumps "")).value.render == "7"
#guard (runFileExact 10000 "t.ll" (jumps "").toUTF8).value.render == "7"

end LLVM2Lean.Tests.InterpCli.Proof
