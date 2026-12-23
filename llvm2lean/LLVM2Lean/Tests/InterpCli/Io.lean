import Interp

/-!
# Tests of a record's output and input fields (`Interp.lean`, *Output and input*)

The fields `stderr`, `outputs`, `inputs_used` and `signal`, and the functions of the trace they
read (`Exec.output`, `Exec.input`, `Exec.descriptors`, `poolOutput`, `poolTrace`):
* on traces built by hand, with output to descriptors 1, 2 and 3 and input from descriptor 0, which
  no built-in emits yet;
* on runs: `puts` writes standard output and leaves the other fields empty; a failing `assert`
  writes glibc's message to standard error, in the default run, the relaxed run and a threaded
  module's pool run;
* the field `signal`: `abort()`, a failing `assert` and an exception unwinding out of `main` end
  with `signaled 6`, which the record reports as `signal` 6, and a run no signal ends has none;
* the rendered fields, after `ub_message`;
* the command line's `--stdin`.
-/

namespace LLVM2Lean.Tests.InterpCli.Io

open LLVM2Lean FVM LLVM2Lean.IR LLVM2Lean.Interp

/-! ## The trace's functions -/

/-- A trace with output to descriptors 1, 3, 2 and 1 again, and input from descriptor 0. -/
def evs : Array Event :=
  #[.out 1 [104, 105], .inp 0 [120], .out 3 [97], .sideeffect, .out 2 [101], .inp 0 [121],
    .out 1 [10]]

#guard (Exec.stdout evs).toList == [104, 105, 10]
#guard (Exec.output 2 evs).toList == [101]
#guard (Exec.output 3 evs).toList == [97]
#guard (Exec.output 4 evs).toList == []
#guard (Exec.input 0 evs).toList == [120, 121]
#guard (Exec.input 1 evs).toList == []
#guard Exec.descriptors evs == ([1, 3, 2], [0])
#guard ioOf evs == { stderr := "e", outputs := [(3, "a")], inputs := [(0, "xy")] }
#guard ioOf #[] == {}
-- The trace's last event, `signaled n`, is the record's `signal`.
#guard (ioOf #[.out 1 [104], .signaled 6]).signal == some 6
#guard (ioOf #[.signaled 6, .out 1 [104]]).signal == none
#guard (ioOf evs).signal == none
-- Bytes that are not UTF-8 decode as standard output does (`decodeOut`).
#guard (ioOf #[.out 2 [0xFF]]).stderr == "�"

/-- The same trace as the pool events of the main thread. -/
def poolEvs : Array (Concurrency.Ev Event Empty) := evs.map fun e => (.root, .ev e)

#guard poolTrace poolEvs == evs
#guard (poolStdout poolEvs).toList == (Exec.stdout evs).toList
#guard (poolOutput 3 poolEvs).toList == [97]

/-! ## Runs -/

/-- `puts("hi")`. -/
def putsSrc : String := "
@s = private constant [3 x i8] c\"hi\\00\"
declare i32 @puts(ptr)
define i32 @main() {
  %r = call i32 @puts(ptr @s)
  ret i32 0
}"

#guard let r := runFileExact 1000000 "t.ll" putsSrc.toUTF8
  r.verdict == "ret" && r.stdout == "hi\n" && r.io == {}
#guard let r := runFile 1000000 "t.ll" putsSrc.toUTF8
  r.verdict == "ret" && r.stdout == "hi\n" && r.io == {}

/-- The declarations and data of a failing `assert(x > 0)` at line 5 of `t.c`, as Clang lowers it
on glibc. -/
def assertDecls : String := "
@.str = private constant [6 x i8] c\"x > 0\\00\"
@.file = private constant [4 x i8] c\"t.c\\00\"
@.fn = private constant [15 x i8] c\"int main(void)\\00\"
declare void @__assert_fail(ptr, ptr, i32, ptr) noreturn nounwind
"

/-- `assert(x > 0)` failing in `main`. -/
def assertSrc : String := assertDecls ++ "
define i32 @main() {
  call void @__assert_fail(ptr @.str, ptr @.file, i32 5, ptr @.fn)
  unreachable
}"

/-- glibc's message for `assertSrc`, without the program's name. -/
def assertMsg : String := "t.c:5: int main(void): Assertion `x > 0' failed.\n"

#guard let r := runFileExact 1000000 "t.ll" assertSrc.toUTF8
  r.verdict == "ret" && (r.value matches .str "abort") && r.stdout == "" &&
    r.io == { stderr := assertMsg, signal := some 6 }
#guard let r := runFile 1000000 "t.ll" assertSrc.toUTF8
  r.verdict == "ret" && (r.value matches .str "abort") &&
    r.io == { stderr := assertMsg, signal := some 6 }

/-- A threaded module: `main` creates and joins a thread, then fails the same `assert`. -/
def assertThreadSrc : String := assertDecls ++ "
declare i32 @pthread_create(ptr, ptr, ptr, ptr)
declare i32 @pthread_join(i64, ptr)
define ptr @t(ptr %a) {
  ret ptr null
}
define i32 @main() {
  %th = alloca i64
  %c = call i32 @pthread_create(ptr %th, ptr null, ptr @t, ptr null)
  %h = load i64, ptr %th
  %j = call i32 @pthread_join(i64 %h, ptr null)
  call void @__assert_fail(ptr @.str, ptr @.file, i32 5, ptr @.fn)
  unreachable
}"

#guard let r := runFileExact 1000000 "t.ll" assertThreadSrc.toUTF8
  r.verdict == "ret" && (r.value matches .str "abort") &&
    r.io == { stderr := assertMsg, signal := some 6 }

/-- `abort()` in `main`, after a `puts`. -/
def abortSrc : String := "
@s = private constant [3 x i8] c\"hi\\00\"
declare i32 @puts(ptr)
declare void @abort() noreturn nounwind
define i32 @main() {
  %r = call i32 @puts(ptr @s)
  call void @abort()
  unreachable
}"

#guard let r := runFileExact 1000000 "t.ll" abortSrc.toUTF8
  r.verdict == "ret" && (r.value matches .str "abort") && r.stdout == "hi\n" &&
    r.io == { signal := some 6 }
#guard let r := runFile 1000000 "t.ll" abortSrc.toUTF8
  r.verdict == "ret" && (r.value matches .str "abort") && r.io == { signal := some 6 }

/-- An exception unwinding out of `main` (`int main() { throw 1; }`), which the runtime ends with
`std::terminate`. -/
def uncaughtSrc : String := "
@_ZTIi = external constant ptr
define i32 @main() {
  %1 = call ptr @__cxa_allocate_exception(i64 4)
  store i32 1, ptr %1, align 16
  call void @__cxa_throw(ptr %1, ptr @_ZTIi, ptr null)
  unreachable
}
declare ptr @__cxa_allocate_exception(i64)
declare void @__cxa_throw(ptr, ptr, ptr)"

#guard let r := runFileExact 1000000 "t.ll" uncaughtSrc.toUTF8
  r.verdict == "ret" && (r.value matches .str "abort") && r.io == { signal := some 6 }

/-! ## The rendered fields -/

#guard ({ file := "f.ll", verdict := "ret", value := .num 0, io := ioOf evs } : Record).render ==
  "{\"file\": \"f.ll\", \"mode\": \"det\", \"verdict\": \"ret\", \"value\": 0, " ++
  "\"stdout\": \"\", \"ub_message\": null, \"stderr\": \"e\", \"outputs\": {\"3\": \"a\"}, " ++
  "\"inputs_used\": {\"0\": \"xy\"}, \"signal\": null, \"detail\": null, " ++
  "\"stage\": \"run\", " ++
  "\"internal_choices\": null, \"alloc_choices\": null, \"layout_choices\": null}"
-- A run's record, the three fields empty (`Tests/InterpCli/Oracle.lean`'s full record).
#guard (runFile 10000 "t.ll" "define i32 @main() {\n  ret i32 300\n}\n".toUTF8).render ==
  "{\"file\": \"t.ll\", \"mode\": \"det\", \"verdict\": \"ret\", \"value\": 44, " ++
  "\"stdout\": \"\", \"ub_message\": null, \"stderr\": \"\", \"outputs\": {}, " ++
  "\"inputs_used\": {}, \"signal\": null, \"detail\": null, \"stage\": \"run\", " ++
  "\"internal_choices\": 0, \"alloc_choices\": 0, \"layout_choices\": 4}"
-- A run ended by a signal renders its number.
#guard ({ file := "f.ll", verdict := "ret", value := .str "abort", io := { signal := some 6 } } :
    Record).render ==
  "{\"file\": \"f.ll\", \"mode\": \"det\", \"verdict\": \"ret\", \"value\": \"abort\", " ++
  "\"stdout\": \"\", \"ub_message\": null, \"stderr\": \"\", \"outputs\": {}, " ++
  "\"inputs_used\": {}, \"signal\": 6, \"detail\": null, \"stage\": \"run\", " ++
  "\"internal_choices\": null, \"alloc_choices\": null, \"layout_choices\": null}"
-- The outcome compared with llubi's keeps its four fields.
#guard (({ file := "f.ll", verdict := "ret", io := ioOf evs } : Record).outcome.map (·.1)) ==
  ["verdict", "value", "stdout", "ub_message"]

/-! ## The command line -/

#guard match parseArgs {} ["--stdin", "in.txt", "f.ll"] with
  | .ok c => c.stdin == some "in.txt" && c.files == #["f.ll"]
  | .error _ => false
#guard match parseArgs {} ["f.ll"] with
  | .ok c => c.stdin.isNone
  | .error _ => false
#guard (parseArgs {} ["--stdin", "a", "--stdin", "b", "f.ll"]) matches .error _

end LLVM2Lean.Tests.InterpCli.Io
