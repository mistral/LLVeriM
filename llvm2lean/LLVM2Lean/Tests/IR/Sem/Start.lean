import LLVM2Lean.Frontend.Elab
import LLVM2Lean.IR.Syntax.Wf
import LLVM2Lean.IR.Sem.Exec

/-!
# Tests of the start link (`LLVM2Lean/IR/Sem/Libc/Start.lean`)

Whole programs linked with the C library's start file and data (`Start.link`), run through the
fuelled driver from the start function (`Start.startFn`), at the zero oracle or at an oracle whose
environment answers give a start state (`Start.answers`): the data symbols the link models (the
standard streams, `environ`), `main`'s arguments from the start built-ins, and the modules the link
refuses.
-/

namespace LLVM2Lean.Tests.IR.Sem.Start

open LLVM2Lean FVM LLVM2Lean.IR LLVM2Lean.Frontend

/-- The module of `src`, checked. -/
def modOf (src : String) : Except String Module := do
  let .ok m := elaborateText src | throw "rejected"
  let .ok () := m.wf | throw "ill-formed"
  return m

/-- How a halted run ended: its result, or its outcome. -/
def verdict : Exec.Halt Event MCfg MEnd → String
  | .done _ (.ok (.ret (.int _ (.val x))), _) => s!"ret {x.toNat}"
  | .done _ (.ok (.ret .unit), _) => "ret void"
  | .done _ (.error (.ub _), _) => "ub"
  | .done _ (.error (.unsupported w), _) => s!"unsupported: {w}"
  | .done _ (.error (.exit c), _) => s!"exit {c.toNat}"
  | .done _ _ => "other"
  | .outOfFuel .. => "out of fuel"
  | .stuck _ => "stuck"

/-- The linked module of `src`, if the link accepts it. -/
def linked (src : String) : Option Module :=
  (modOf src).toOption.bind fun m => (Start.link m).toOption

/-- Run `main` of `src` itself, unlinked, at the zero oracle. -/
def runMain (src : String) (fuel : Nat := 100000) : String :=
  match modOf src with
  | .error e => e
  | .ok m =>
    match m.funcs.findIdx? (·.name == "main") with
    | none => "no main"
    | some f => verdict (Exec.run {} m (Exec.callSetup m f []) Orc.zero (fun () _ _ => ()) fuel ()).1

/-- Run the program `src`: link it, then run the start function at the oracle whose environment
answers give the start state `args`, `env` (`Start.answers`), after which every answer is zero. -/
def runProg (src : String) (args env : List String := []) (fuel : Nat := 100000) : String :=
  match modOf src with
  | .error e => e
  | .ok m =>
    match Start.link m with
    | .error e => s!"refused: {e}"
    | .ok lm =>
      let o := Orc.ofList [] (Start.answers lm args env)
      verdict (Exec.run {} lm (Exec.callSetup lm (Start.startFn lm) []) o (fun () _ _ => ())
        fuel ()).1

/-! ## The standard streams -/

/-- `fputs(s, stdout)`: a guard name with a stream argument. -/
def fputsSrc : String := "
@stdout = external global ptr
@.s = private constant [3 x i8] c\"hi\\00\"
declare i32 @fputs(ptr noundef, ptr noundef)
define i32 @main() {
  %f = load ptr, ptr @stdout
  %r = call i32 @fputs(ptr noundef @.s, ptr noundef %f)
  ret i32 0
}
"

-- Unlinked, `stdout` is a declaration like any other: it holds the environment's bytes, zero at
-- this oracle, so the argument is null; linked, it is the stream's address. Either way the call is
-- refused by name, `unsupported`, not UB.
#guard (runMain fputsSrc).startsWith "unsupported"
#guard (runProg fputsSrc).startsWith "unsupported"

/-- `stdout` points to a `FILE` object, which the link adds. -/
def stdoutSrc : String := "
@stdout = external global ptr
define i32 @main() {
  %f = load ptr, ptr @stdout
  %c = icmp ne ptr %f, null
  %r = zext i1 %c to i32
  ret i32 %r
}
"

#guard runProg stdoutSrc == "ret 1"
#guard ((linked stdoutSrc).map fun lm => lm.globals.toList.map (·.name)) ==
  some ["stdout", "_IO_2_1_stdout_"]

/-- `stdout` and its object both declared: the stream points to the module's object. -/
def stdoutObjSrc : String := "
@stdout = external global ptr
@_IO_2_1_stdout_ = external global [216 x i8]
define i32 @main() {
  %f = load ptr, ptr @stdout
  %c = icmp eq ptr %f, @_IO_2_1_stdout_
  %r = zext i1 %c to i32
  ret i32 %r
}
"

#guard runProg stdoutObjSrc == "ret 1"

/-- No stream declared: the link adds no `FILE` object. -/
def plainSrc : String := "
define i32 @main() {
  ret i32 7
}
"

#guard runProg plainSrc == "ret 7"
#guard ((linked plainSrc).map fun lm => (lm.globals.size, lm.decls.size, lm.funcs.size)) ==
  some (0, 0, 2)

/-! ## `main`'s arguments and `environ` -/

/-- `main(argc, argv, envp)` sees `envp == environ`. -/
def envpSrc : String := "
@environ = external global ptr
define i32 @main(i32 %argc, ptr %argv, ptr %envp) {
  %e = load ptr, ptr @environ
  %c = icmp eq ptr %e, %envp
  %r = zext i1 %c to i32
  ret i32 %r
}
"

#guard runProg envpSrc == "ret 1"
#guard runProg envpSrc ["prog", "x"] ["HOME=/"] == "ret 1"

/-- `argc`, and the length of `argv[argc - 1]`. -/
def argvSrc : String := "
declare i64 @strlen(ptr)
define i32 @main(i32 %argc, ptr %argv) {
  %i = sub i32 %argc, 1
  %ix = sext i32 %i to i64
  %p = getelementptr ptr, ptr %argv, i64 %ix
  %s = load ptr, ptr %p
  %n = call i64 @strlen(ptr %s)
  %n32 = trunc i64 %n to i32
  %r = mul i32 %argc, 100
  %t = add i32 %r, %n32
  ret i32 %t
}
"

-- llubi's start state: `argv = {\"FILE\", NULL}`.
#guard runProg argvSrc ["a.ll"] == "ret 104"
#guard runProg argvSrc ["prog", "hello"] == "ret 205"

/-- `argv[argc]` is null, and the strings are writable. -/
def argvEndSrc : String := "
define i32 @main(i32 %argc, ptr %argv) {
  %ix = sext i32 %argc to i64
  %p = getelementptr ptr, ptr %argv, i64 %ix
  %e = load ptr, ptr %p
  %s = load ptr, ptr %argv
  store i8 65, ptr %s
  %b = load i8, ptr %s
  %c = icmp eq ptr %e, null
  %z = zext i1 %c to i8
  %t = add i8 %b, %z
  %r = zext i8 %t to i32
  ret i32 %r
}
"

#guard runProg argvEndSrc ["x"] == "ret 66"

/-- `free(argv)`: not a heap block, UB. -/
def freeArgvSrc : String := "
declare void @free(ptr)
define i32 @main(i32 %argc, ptr %argv) {
  call void @free(ptr %argv)
  ret i32 0
}
"

#guard runProg freeArgvSrc ["x"] == "ub"

/-- At the zero oracle the start state is empty: `argc = 0`, `argv[0]` null. -/
def argcSrc : String := "
define i32 @main(i32 %argc, ptr %argv) {
  %s = load ptr, ptr %argv
  %c = icmp eq ptr %s, null
  %z = zext i1 %c to i32
  %r = add i32 %argc, %z
  ret i32 %r
}
"

#guard runProg argcSrc == "ret 1"

/-- A `void main` and an unusual parameter list: the start function passes zero values. -/
def voidSrc : String := "
define void @main(i64 %a) {
  ret void
}
"

#guard runProg voidSrc == "ret void"

/-! ## Modules the link refuses -/

/-- A data symbol the link does not model. -/
def optargSrc : String := "
@optarg = external global ptr
define i32 @main() {
  ret i32 0
}
"

#guard (runProg optargSrc).startsWith "refused: the C library's data symbol @optarg"

/-- `environ` and `__environ`, one object in the library. -/
def bothEnvSrc : String := "
@environ = external global ptr
@__environ = external global ptr
define i32 @main() {
  ret i32 0
}
"

#guard (runProg bothEnvSrc).startsWith "refused: both environ"

/-- A symbol of the start link's own. -/
def ownSrc : String := "
declare i32 @__llvm2lean.argc()
define i32 @main() {
  ret i32 0
}
"

#guard (runProg ownSrc).startsWith "refused: the module names a symbol of the start link"

/-- No `main`. -/
def noMainSrc : String := "
define i32 @f() {
  ret i32 0
}
"

#guard (runProg noMainSrc).startsWith "refused: no function main"

/-! ## The start state's answers -/

#guard Libc.startVecAnswers ["ab", ""] == [2, 0, 96, 97]
#guard Libc.startBytes [2, 0] [97, 98] == [97, 98, 0, 0]
#guard Libc.startOffsets [2, 0, 3] 0 == [0, 3, 4]
#guard ([96, 97].map Libc.startByte) == [97, 98]

end LLVM2Lean.Tests.IR.Sem.Start
