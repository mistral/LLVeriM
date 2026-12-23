import LLVM2Lean.Tests.IR.Sem.Getenv
import LLVM2Lean.Tests.IR.Sem.StrWrite
import LLVM2Lean.Tests.IR.Sem.Conv

/-!
# Tests of the start state's writable strings, `strxfrm` at `n = 0` and `atof`'s `errno`

Whole programs, linked by the start link (`Start.link`) where they read the start state or
`errno`. The guards pin:

* which start strings a program may write (`Libc.startVec`): `argv`'s and both pointer arrays,
  but not `envp`'s, which `getenv` returns (C17 7.22.4.6p4; `corpus/llvm-readings`, row L23),
  unless the program has set `environ` to its own array;
* `strxfrm(d, s, 0)`: only a null `d` is exempt from validity (C17 7.24.4.5p2);
* `atof` on an empty subject: `errno` unchanged (glibc) or `EINVAL` (musl), an environment choice
  (row L07), narrowed to glibc's answer where `memory(...)` forbids writing `errno`, as the
  `memory(read)` LLVM gives `atof` does.
-/

namespace LLVM2Lean.Tests.IR.Sem.FixS

open LLVM2Lean FVM LLVM2Lean.IR LLVM2Lean.Frontend
open LLVM2Lean.Tests.IR.Sem.Conv (runOut llStr)

/-! ## The start strings -/

/-- `main(argc, argv, envp)` runs `body`, then returns `0`. -/
def startProg (body : String) (globals : String := "") : String := s!"
@name = private constant [2 x i8] c\"X\\00\"
{globals}
declare ptr @getenv(ptr)
define i32 @main(i32 %argc, ptr %argv, ptr %envp) \{
{body}
}"

/-- A store of the byte `7` (55) through `getenv("X")`'s result, then its first byte. -/
def storeGetenv : String := "  %v = call ptr @getenv(ptr @name)
  store i8 55, ptr %v
  %b = load i8, ptr %v
  %r = zext i8 %b to i32
  ret i32 %r"

-- A write through `getenv`'s result into the start environment is UB (C17 7.22.4.6p4).
#guard Tests.IR.Sem.Start.runProg (startProg storeGetenv) [] ["X=1"] == "ub"
-- So is a write into an `envp` string, through `envp` itself.
#guard Tests.IR.Sem.Start.runProg (startProg "  %s = load ptr, ptr %envp
  store i8 55, ptr %s
  ret i32 0") [] ["X=1"] == "ub"
-- Reading them stays defined: the value's first byte.
#guard Tests.IR.Sem.Start.runProg (startProg "  %v = call ptr @getenv(ptr @name)
  %b = load i8, ptr %v
  %r = zext i8 %b to i32
  ret i32 %r") [] ["X=1"] == "ret 49"
-- An `argv` string is writable (C17 5.1.2.2.1p2).
#guard Tests.IR.Sem.Start.runProg (startProg "  %s = load ptr, ptr %argv
  store i8 55, ptr %s
  %b = load i8, ptr %s
  %r = zext i8 %b to i32
  ret i32 %r") ["prog"] ["X=1"] == "ret 55"
-- `envp`'s array is writable: a null first pointer ends the environment.
#guard Tests.IR.Sem.Start.runProg (startProg "  store ptr null, ptr %envp
  %v = call ptr @getenv(ptr @name)
  %n = icmp eq ptr %v, null
  %r = zext i1 %n to i32
  ret i32 %r") [] ["X=1"] == "ret 1"
-- A string of the program's own, placed by assigning `environ`, is writable (POSIX.1-2024's
-- exception).
#guard Tests.IR.Sem.Start.runProg (startProg s!"  store ptr @arr, ptr @environ\n{storeGetenv}"
  "@environ = external global ptr
@e0 = private global [4 x i8] c\"X=1\\00\"
@arr = private global [2 x ptr] [ptr @e0, ptr null]") [] ["X=1"] == "ret 55"

/-! ## `strxfrm(d, s, 0)` -/

open StrWrite in
/-- `strxfrm(d, "hello", 0)` after `pre`, which defines `%d`; the result. -/
def xfrm0 (pre : String) (decls : String := "") : String × String :=
  Tests.IR.Sem.Libc.run (prog gHello s!"{dXfrm}\n{decls}" s!"{pre}
  %n = call i64 @strxfrm(ptr %d, ptr @s, i64 0)
  %t = trunc i64 %n to i32
  ret i32 %t")

-- A valid destination: nothing written, the length returned; a null one as before.
#guard xfrm0 "  %d = alloca [1 x i8]" == ("ret 5", "")
#guard xfrm0 "  %d = getelementptr i8, ptr null, i64 0" == ("ret 5", "")
-- A freed destination is UB (C17 7.1.4p1 with 6.2.4p2), even for no bytes.
#guard xfrm0 "  %d = call ptr @malloc(i64 8)\n  call void @free(ptr %d)"
  "declare ptr @malloc(i64)\ndeclare void @free(ptr)" == ("ub", "")
-- So is a read-only one: `d` is not const-qualified (C17 7.1.4p1).
#guard xfrm0 "  %d = getelementptr i8, ptr @s, i64 0" == ("ub", "")

/-! ## `atof`'s `errno` on an empty subject -/

/-- `atof` on `str` (with the call attributes `attrs`) after storing 777 into `errno`, at the
environment answers `env`: `errno` printed, or the outcome. -/
def atofErrno (str : String) (env : List Nat := []) (attrs : String := "") : String :=
  runOut s!"@s = private constant [{str.length + 1} x i8] c\"{llStr str}\\00\"
@fmt = private constant [4 x i8] c\"%d\\0A\\00\"
declare double @atof(ptr)
declare ptr @__errno_location()
declare i32 @printf(ptr, ...)
define i32 @main() \{
  %e = call ptr @__errno_location()
  store i32 777, ptr %e
  %r = call double @atof(ptr @s){attrs}
  %v = load i32, ptr %e
  %c = call i32 (ptr, ...) @printf(ptr @fmt, i32 %v)
  ret i32 0
}" env

-- glibc's answer at the zero oracle, musl's `EINVAL` (22) at the answer 1 (L07).
#guard atofErrno "abc" == "777\n"
#guard atofErrno "abc" [1] == "22\n"
#guard atofErrno "" [1] == "22\n"
#guard atofErrno "  -" [1] == "22\n"
-- A subject: no choice, `errno` unchanged.
#guard atofErrno "1.5" [1] == "777\n"
-- Under `memory(read)`, as LLVM marks `atof`, the attribute settles the choice: `errno`
-- unchanged at every answer, and no run is UB; adding `errnomem: write` keeps both answers.
#guard atofErrno "abc" [1] " memory(read)" == "777\n"
#guard atofErrno "abc" [] " memory(read)" == "777\n"
#guard atofErrno "abc" [1] " memory(read, errnomem: write)" == "22\n"
-- A module that declares `atof` gets the `errno` object; `atoi` sets nothing.
#guard Libc.Fn.usesErrno (.conv .atof) && !Libc.Fn.usesErrno (.conv .atoi)

end LLVM2Lean.Tests.IR.Sem.FixS
