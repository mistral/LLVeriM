import LLVM2Lean.Tests.IR.Sem.Start

/-!
# Tests of the environment's searches (`LLVM2Lean/IR/Sem/Libc/Getenv.lean`)

`getenv`, `secure_getenv` and `__secure_getenv` on whole programs linked by the start link
(`Start.link`), whose start state gives the environment (`Start.answers`): a set and an unset
variable, `environ` declared or the link's own, an array the program sets (a null `environ`, a
string without `=`, an array without its null pointer), the names glibc and musl read
differently, the `captures` bar, and the modules the link refuses. A run's `ret` prints the `i32`
result unsigned.
-/

namespace LLVM2Lean.Tests.IR.Sem.Getenv

open LLVM2Lean FVM LLVM2Lean.IR LLVM2Lean.Frontend LLVM2Lean.Tests.IR.Sem.Start

/-- `main` calls `fn` on the name `name` (a constant string) and returns the value's first byte,
or `1000` for a null result. `pre` runs first, `globals` are added. -/
def firstByte (name : String) (fn : String := "getenv") (pre globals : String := "") : String :=
  s!"
@name = private constant [{name.length + 1} x i8] c\"{name}\\00\"
{globals}
declare ptr @{fn}(ptr)
define i32 @main() \{
{pre}
  %v = call ptr @{fn}(ptr @name)
  %n = icmp eq ptr %v, null
  br i1 %n, label %none, label %some
none:
  ret i32 1000
some:
  %b = load i8, ptr %v
  %r = zext i8 %b to i32
  ret i32 %r
}"

/-! ## The start state's environment -/

-- A set variable: the value's first byte, `/`; an unset one: null.
#guard runProg (firstByte "HOME") [] ["HOME=/root", "X=1"] == "ret 47"
#guard runProg (firstByte "X") [] ["HOME=/root", "X=1"] == "ret 49"
#guard runProg (firstByte "PATH") [] ["HOME=/root", "X=1"] == "ret 1000"
-- A prefix of a name is not the name; an empty value is a value (its NUL, not null).
#guard runProg (firstByte "HOM") [] ["HOME=/root"] == "ret 1000"
#guard runProg (firstByte "E") [] ["E="] == "ret 0"
#guard runProg (firstByte "E") [] ["F=1", "E="] == "ret 0"
-- The first string that matches wins.
#guard runProg (firstByte "A") [] ["A=1", "A=2"] == "ret 49"
-- The empty environment, and the empty name (null in glibc and musl, even for a string `=x`).
#guard runProg (firstByte "HOME") == "ret 1000"
#guard runProg (firstByte "") [] ["=x"] == "ret 1000"
-- `secure_getenv` and `__secure_getenv` act as `getenv` (`start-not-secure`).
#guard runProg (firstByte "X" "secure_getenv") [] ["X=1"] == "ret 49"
#guard runProg (firstByte "X" "__secure_getenv") [] ["X=1"] == "ret 49"
#guard runProg (firstByte "Y" "secure_getenv") [] ["X=1"] == "ret 1000"

/-- The result points into the start's string, after its `=`: `main` returns `1` when it is
`envp[1] + 2`. -/
def intoEnvp : String := "
@name = private constant [2 x i8] c\"X\\00\"
declare ptr @getenv(ptr)
define i32 @main(i32 %argc, ptr %argv, ptr %envp) {
  %v = call ptr @getenv(ptr @name)
  %s1 = getelementptr ptr, ptr %envp, i64 1
  %s = load ptr, ptr %s1
  %e = getelementptr i8, ptr %s, i64 2
  %c = icmp eq ptr %v, %e
  %r = zext i1 %c to i32
  ret i32 %r
}"

#guard runProg intoEnvp [] ["A=1", "X=yz"] == "ret 1"

/-! ## `environ` declared, or the link's own -/

-- A module that declares `environ`: the search reads it, and a null `environ` gives null.
def declEnv : String := "@environ = external global ptr"
#guard runProg (firstByte "X" (globals := declEnv)) [] ["X=1"] == "ret 49"
#guard runProg (firstByte "X" (globals := declEnv) (pre := "  store ptr null, ptr @environ"))
  [] ["X=1"] == "ret 1000"
#guard runProg (firstByte "X" (globals := "@__environ = external global ptr")
  (pre := "  store ptr null, ptr @__environ")) [] ["X=1"] == "ret 1000"

-- Without a declaration, the link adds its own `environ`, local to the module.
#guard ((linked (firstByte "X")).map fun lm => lm.globals.toList.map (·.name)) ==
  some ["name", "__llvm2lean.environ"]
#guard ((linked (firstByte "X" (globals := declEnv))).map fun lm =>
  lm.globals.toList.map (·.name)) == some ["name", "environ"]

/-! ## An array the program sets -/

/-- `environ` set to the program's array `@arr` before the search. -/
def ownArr (name arr : String) : String :=
  firstByte name (globals := s!"{declEnv}\n{arr}") (pre := "  store ptr @arr, ptr @environ")

def arrFoo : String := "
@e0 = private constant [4 x i8] c\"FOO\\00\"
@e1 = private constant [8 x i8] c\"FOOD=ab\\00\"
@arr = private global [3 x ptr] [ptr @e0, ptr @e1, ptr null]"

-- A string without `=` matches no name, not even its own text.
#guard runProg (ownArr "FOO" arrFoo) == "ret 1000"
#guard runProg (ownArr "FOOD" arrFoo) == "ret 97"
-- An array without its null pointer: the load past its object is UB.
#guard runProg (ownArr "Y" "
@e0 = private constant [4 x i8] c\"X=1\\00\"
@arr = private global [1 x ptr] [ptr @e0]") == "ub"
-- A string without its NUL in its object: UB, as for `strlen`.
#guard runProg (ownArr "Y" "
@e0 = private constant [3 x i8] c\"X=1\"
@arr = private global [2 x ptr] [ptr @e0, ptr null]") == "ub"
-- A poison pointer in the array: UB.
#guard runProg (ownArr "Y" "@arr = private global [2 x ptr] [ptr poison, ptr null]") == "ub"
-- An invalid name: UB, even with a null `environ`.
#guard runProg "
@environ = external global ptr
declare ptr @getenv(ptr)
define i32 @main() {
  store ptr null, ptr @environ
  %v = call ptr @getenv(ptr null)
  ret i32 0
}" == "ub"

/-! ## A name that contains `=`

glibc compares it as any name, musl returns null: `unsupported` where they differ. -/

def arrEq : String := "
@e0 = private constant [6 x i8] c\"A=B=C\\00\"
@arr = private global [2 x ptr] [ptr @e0, ptr null]"

#guard (runProg (ownArr "A=B" arrEq)).startsWith "unsupported: getenv: a name that contains '='"
#guard runProg (ownArr "A=D" arrEq) == "ret 1000"
#guard runProg (ownArr "A" arrEq) == "ret 66"

/-! ## The `captures` bar

`@leak` keeps its `captures(none)` argument in a slot of 16 bytes whose last 8 are zero, and
searches the environment for the slot as a name: the search reads the address bits of the
pointer, which `captures(none)` keeps private. The call is `unsupported`; without
`captures(none)` it is defined. -/

def leakName (caps : Bool) : String := s!"
declare ptr @getenv(ptr)
define void @leak(ptr {if caps then "captures(none) " else ""}%p) noinline \{
  %slot = alloca [2 x i64]
  %hi = getelementptr i8, ptr %slot, i64 8
  store i64 0, ptr %hi
  store ptr %p, ptr %slot
  %r = call ptr @getenv(ptr %slot)
  ret void
}
define i32 @main() \{
  %p = alloca i32
  call void @leak(ptr %p)
  ret i32 0
}"

#guard (runProg (leakName true) [] ["X=1"]).startsWith "unsupported"
#guard runProg (leakName false) [] ["X=1"] == "ret 0"

/-! ## Modules the link has not seen, or refuses -/

-- Unlinked, there is no `environ` to search.
#guard (runMain (firstByte "X")).startsWith
  "unsupported: getenv: environ is set by the start link"
-- A module that searches the environment may not define `environ` itself.
#guard (runProg (firstByte "X" (globals := "@environ = global ptr null"))).startsWith
  "refused: a definition of environ or __environ"
-- A `getenv` at another prototype is not the built-in: no `environ` is added.
#guard ((linked "
declare i32 @getenv(ptr)
define i32 @main() {
  ret i32 0
}").map fun lm => lm.globals.size) == some 0

/-! ## The attribute rows -/

#guard (Libc.Fn.argEffect (.env .getenv) 0).reads && !(Libc.Fn.argEffect (.env .getenv) 0).returned
#guard !(Libc.Fn.env .getenv).maySync
#guard Libc.Fn.ofName? "__secure_getenv" == some (.env .secureGetenvOld)

end LLVM2Lean.Tests.IR.Sem.Getenv
