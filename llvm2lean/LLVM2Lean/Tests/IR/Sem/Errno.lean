import LLVM2Lean.Frontend.Elab
import LLVM2Lean.IR.Syntax.Wf
import LLVM2Lean.IR.Sem.Exec

/-!
# Tests of `errno` in the initial thread (`Start.errnoGlobal`, `Libc.errnoSet`, `Libc.execErrno`)

Whole programs linked by the start link (`Start.link`), run through the fuelled driver from the
start function: the object the link adds and when it adds it, `__errno_location`, the values the
built-ins store on a failure (`ENOMEM` for an allocation, an environment answer for an output
error), the check that a `memory(...)` excluding the write makes the failure UB, and the modules
the link has not seen, where `errno` keeps its former meaning.
-/

namespace LLVM2Lean.Tests.IR.Sem.Errno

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

/-- Run the program `src` under `cfg`: link it, then run the start function at the oracle whose
environment answers are `env`, then zero. -/
def runProg (src : String) (cfg : SemCfg := {}) (env : List Nat := []) (fuel : Nat := 100000) :
    String :=
  match modOf src with
  | .error e => e
  | .ok m =>
    match Start.link m with
    | .error e => s!"refused: {e}"
    | .ok lm =>
      verdict (Exec.run cfg lm (Exec.callSetup lm (Start.startFn lm) []) (Orc.ofList [] env)
        (fun () _ _ => ()) fuel ()).1

/-- Run `main` of `src` itself, unlinked, at the zero oracle. -/
def runMain (src : String) (cfg : SemCfg := {}) (fuel : Nat := 100000) : String :=
  match modOf src with
  | .error e => e
  | .ok m =>
    match m.funcs.findIdx? (·.name == "main") with
    | none => "no main"
    | some f => verdict (Exec.run cfg m (Exec.callSetup m f []) Orc.zero (fun () _ _ => ()) fuel ()).1

/-- A configuration under which every allocation fails: a heap cap of no byte. -/
def noHeap : SemCfg := { heapLimit := some 0 }

/-! ## The object -/

/-- `errno` read through `__errno_location` at startup. -/
def readSrc : String := "
declare ptr @__errno_location()
define i32 @main() {
  %e = call ptr @__errno_location()
  %v = load i32, ptr %e
  ret i32 %v
}
"

-- The link adds the object, local to the module, zero at startup (C17 7.5p3).
#guard (linked readSrc).any fun lm =>
  lm.globals.any (·.name == Start.errnoName) &&
    (lm.globals.findIdx? (·.name == Start.errnoName)).any lm.localGlobals.contains
#guard runProg readSrc == "ret 0"
-- Unlinked, there is no object: `__errno_location` is `unsupported`.
#guard (runMain readSrc).startsWith "unsupported"

/-- A module that declares nothing that reads or sets `errno`. -/
def plainSrc : String := "
define i32 @main() {
  ret i32 3
}
"

-- No object then: the linked module's globals stay the module's (`Start.needsErrno`).
#guard (linked plainSrc).any (·.globals.isEmpty)
#guard runProg plainSrc == "ret 3"

/-- A declared `@errno`: no C library defines that symbol. -/
def errnoSymSrc : String := "
@errno = external global i32
define i32 @main() {
  %v = load i32, ptr @errno
  ret i32 %v
}
"

#guard (runProg errnoSymSrc).startsWith "refused"

/-! ## Failures that set it -/

/-- `malloc` that may fail, then `errno`. -/
def mallocSrc : String := "
declare ptr @malloc(i64)
declare ptr @__errno_location()
define i32 @main() {
  %p = call ptr @malloc(i64 16)
  %e = call ptr @__errno_location()
  %v = load i32, ptr %e
  ret i32 %v
}
"

-- A failing allocation sets `ENOMEM` (12); a successful one leaves `errno` alone.
#guard runProg mallocSrc noHeap == "ret 12"
#guard runProg mallocSrc == "ret 0"

/-- `malloc` that may fail under a `memory(...)` that excludes writing `errno`. -/
def mallocNoErrnoSrc : String := "
declare ptr @malloc(i64) memory(inaccessiblemem: readwrite)
define i32 @main() {
  %p = call ptr @malloc(i64 16)
  ret i32 0
}
"

-- The failure is UB, linked or not: the write is the call's.
#guard runProg mallocNoErrnoSrc noHeap == "ub"
#guard runMain mallocNoErrnoSrc noHeap == "ub"
#guard runProg mallocNoErrnoSrc == "ret 0"

/-- `puts` that may fail, then `errno`. -/
def putsSrc : String := "
@.s = private constant [3 x i8] c\"hi\\00\"
declare i32 @puts(ptr)
declare ptr @__errno_location()
define i32 @main() {
  %r = call i32 @puts(ptr @.s)
  %e = call ptr @__errno_location()
  %v = load i32, ptr %e
  ret i32 %v
}
"

-- An output error (`writeOrFail`'s odd answer) sets an error number the environment chooses, in
-- `[1, 4095]`: the answers are the call's end (`0`, it goes on), the write's (`1`, an error), then
-- `errno`'s (`6`, giving `7`).
#guard runProg putsSrc (env := [0, 1, 6]) == "ret 7"
#guard runProg putsSrc (env := [0, 1, 4095]) == "ret 1"
-- A successful write leaves `errno` alone.
#guard runProg putsSrc == "ret 0"

/-! ## The module's own accesses, judged under `errnomem`

An access to the object counts under `errnomem`, and through a pointer based on an argument under
`argmem` too, as LLVM's alias analysis takes the union of the kinds; never under `other`
(`StG.errnoAt`, `Act.errnoView`). -/

/-- A store to `errno` from a function whose `memory(...)` is `attrs`, then `errno` read back. -/
def storeSrc (attrs : String) : String := s!"
declare ptr @__errno_location()
define void @set() {attrs} \{
  %e = call ptr @__errno_location()
  store i32 5, ptr %e
  ret void
}
define i32 @main() \{
  call void @set()
  %e = call ptr @__errno_location()
  %v = load i32, ptr %e
  ret i32 %v
}
"

-- Under `errnomem: none` the store is UB, whatever `other` allows (LangRef `memory`).
#guard runProg (storeSrc "memory(readwrite, errnomem: none)") == "ub"
#guard runProg (storeSrc "memory(none)") == "ub"
-- Under `errnomem: read` too ("Writing to the location is immediate undefined behavior").
#guard runProg (storeSrc "memory(readwrite, errnomem: read)") == "ub"
-- Under `errnomem: write` alone it is defined, though `other` is `none`.
#guard runProg (storeSrc "memory(errnomem: write)") == "ret 5"
#guard runProg (storeSrc "memory(errnomem: readwrite)") == "ret 5"
#guard runProg (storeSrc "") == "ret 5"

/-- The same store through an argument, from a function whose `memory(...)` is `attrs`. -/
def storeArgSrc (attrs : String) : String := s!"
declare ptr @__errno_location()
define void @set(ptr %e) {attrs} \{
  store i32 6, ptr %e
  ret void
}
define i32 @main() \{
  %e = call ptr @__errno_location()
  call void @set(ptr %e)
  %v = load i32, ptr %e
  ret i32 %v
}
"

-- Through an argument, `argmem` covers the object as `errnomem` does: the store is defined under
-- either right alone.
#guard runProg (storeArgSrc "memory(argmem: readwrite)") == "ret 6"
#guard runProg (storeArgSrc "memory(argmem: write)") == "ret 6"
#guard runProg (storeArgSrc "memory(argmem: readwrite, errnomem: write)") == "ret 6"
#guard runProg (storeArgSrc "memory(errnomem: write)") == "ret 6"
-- Under neither, it is UB: `argmem: read` with `errnomem: none`.
#guard runProg (storeArgSrc "memory(argmem: read)") == "ub"
-- `argmem` covers it where it is `other`'s right too: the function then roots its pointer
-- arguments (`MemEffects.argKinds`), so the store through the argument is told apart from one
-- through `__errno_location`'s result, which `other` does not cover (`storeSrc` above).
#guard runProg (storeArgSrc "memory(readwrite, errnomem: none)") == "ret 6"
#guard runProg (storeArgSrc "memory(write, errnomem: read)") == "ret 6"

/-- The same store through an argument that points to `main`'s own local, in a module whose
initial thread has an `errno` object. -/
def storeLocalSrc (attrs : String) : String := s!"
declare ptr @__errno_location()
define void @set(ptr %p) {attrs} \{
  store i32 6, ptr %p
  ret void
}
define i32 @main() \{
  %p = alloca i32
  call void @set(ptr %p)
  %v = load i32, ptr %p
  ret i32 %v
}
"

-- No argument points to the object, so `memory(readwrite, errnomem: none)` roots none
-- (`MemEffects.rootKinds`): the store is judged under `other`'s right, as `argmem`'s is the same.
#guard runProg (storeLocalSrc "memory(readwrite, errnomem: none)") == "ret 6"
#guard runProg (storeLocalSrc "memory(argmem: write)") == "ret 6"
#guard runProg (storeLocalSrc "memory(argmem: read)") == "ub"

/-! ## Roots under `errnomem`

`bindRoots` counts the `errnomem` right (`MemEffects.argKinds`) only when an argument points to the
running thread's `errno` object (`StG.errnoArg`, `MemEffects.rootKinds`). -/

/-- `memory(readwrite, errnomem: none)`. -/
def rwNoErrno : MemEffects := { errnomem := .none }

/-- The activation ids `bindRoots` takes for a call under `memory(...)` `eff` with one argument
`q`, its parameter without attributes, in a state with one activation and the `errno` object
`errno`. -/
def idsTaken (eff : MemEffects) (errno : Option Ptr) (q : Ptr) : Option Nat :=
  let s : St :=
    { mem := Mem.empty, addrs := { errno }, acts := [({} : FnAttrs).act 0], nextAct := 1 }
  match (bindRoots {} eff [] [.ptr (.val q)] : M (List Val)).run Orc.zero s with
  | .ret _ (_, s') => some (s'.nextAct - s.nextAct)
  | .div _ => none

/-- The `errno` object at block 1. -/
def errnoObj : Ptr := { blk := 1, off := 0 }

-- A non-null pointer outside the object takes no root, with or without the object.
#guard idsTaken rwNoErrno (some errnoObj) { blk := 2, off := 0 } == some 0
#guard idsTaken rwNoErrno none { blk := 2, off := 0 } == some 0
-- A pointer into the object takes one.
#guard idsTaken rwNoErrno (some errnoObj) { blk := 1, off := 0 } == some 1
-- `argmem` apart from `other` roots any pointer argument; the default `memory(...)` none.
#guard idsTaken { argmem := .write, other := .none } (some errnoObj) { blk := 2, off := 0 } == some 1
#guard idsTaken {} (some errnoObj) { blk := 1, off := 0 } == some 0

/-- Clang 23.1.5's `-O1` output for `void clear(int *p) { *p = 0; }` and
`int use(void) { errno = 5; clear(&errno); return errno; }` (`x86_64-unknown-linux-gnu`), without its
metadata and the attributes the semantics does not read, and a `main` that returns `use()`. Clang
infers `memory(argmem: write)` for `clear`, whose store reaches `errno` through its argument. -/
def clearSrc : String := "
declare ptr @__errno_location() nounwind willreturn memory(none)
define void @clear(ptr nofree noundef writeonly captures(none) initializes((0, 4)) %0) nofree norecurse nosync nounwind willreturn memory(argmem: write) {
  store i32 0, ptr %0, align 4
  ret void
}
define i32 @use() nofree nosync nounwind willreturn memory(readwrite, inaccessiblemem: none) {
  %1 = tail call ptr @__errno_location()
  store i32 5, ptr %1, align 4
  tail call void @clear(ptr noundef nonnull %1)
  %2 = load i32, ptr %1, align 4
  ret i32 %2
}
define i32 @main() {
  %v = call i32 @use()
  ret i32 %v
}
"

#guard runProg clearSrc == "ret 0"

/-- A read of `errno` from a function whose `memory(...)` is `attrs`. -/
def loadSrc (attrs : String) : String := s!"
declare ptr @__errno_location()
define i32 @get() {attrs} \{
  %e = call ptr @__errno_location()
  %v = load i32, ptr %e
  ret i32 %v
}
define i32 @main() \{
  %v = call i32 @get()
  ret i32 %v
}
"

-- Under `errnomem: none` the read is UB (LLVM reads such a function as reading nothing,
-- `noneReadWhy`), whatever `other` allows.
#guard runProg (loadSrc "memory(read, errnomem: none)") == "ub"
#guard runProg (loadSrc "memory(none)") == "ub"
-- Under `errnomem: read` it is defined, though `other` is `none`.
#guard runProg (loadSrc "memory(errnomem: read)") == "ret 0"
-- Under `errnomem: write` a read before the function's own write is poison.
#guard runProg (loadSrc "memory(errnomem: write)") != "ret 0"

/-- Under `errnomem: write`, a read of what the function wrote. -/
def writeReadSrc : String := "
declare ptr @__errno_location()
define i32 @get() memory(errnomem: write) {
  %e = call ptr @__errno_location()
  store i32 9, ptr %e
  %v = load i32, ptr %e
  ret i32 %v
}
define i32 @main() {
  %v = call i32 @get()
  ret i32 %v
}
"

#guard runProg writeReadSrc == "ret 9"

/-- A failing `malloc` in a function whose `memory(...)` allows `errno` alone. -/
def mallocInSrc (attrs : String) : String := s!"
declare ptr @malloc(i64)
declare ptr @__errno_location()
define void @alloc() {attrs} \{
  %p = call ptr @malloc(i64 16)
  ret void
}
define i32 @main() \{
  call void @alloc()
  %e = call ptr @__errno_location()
  %v = load i32, ptr %e
  ret i32 %v
}
"

-- The built-in's store is judged by the caller's `errnomem` too.
#guard runProg (mallocInSrc "memory(inaccessiblemem: readwrite, errnomem: write)") noHeap ==
  "ret 12"
#guard runProg (mallocInSrc "memory(inaccessiblemem: readwrite)") noHeap == "ub"

/-! ## A built-in's store and `noalias`

The library's store into the object is judged by the live activations' `noalias` parameters, as
any access to its block (`Libc.errnoStore`): C's `restrict` (LLVM's `noalias`) lets no other
pointer access, during the call, a location modified through the parameter. -/

/-- `f(&errno, "99999999999999999999")`, `f`'s first parameter with the attributes `pa`: `f` stores
`0` through it (`st`) before `strtol`, which overflows and stores `ERANGE` (34) into `errno`, then
reads it back (`ld`). Clang 23.1.5 `-O2` compiles
`int f(int *restrict p, const char *s) { *p = 0; strtol(s, 0, 10); return *p; }` to `ret i32 0`:
its alias analysis takes `strtol` not to write `*p`. -/
def restrictSrc (pa : String) (st ld : Bool) : String := s!"
@s = private constant [21 x i8] c\"99999999999999999999\\00\"
declare ptr @__errno_location()
declare i64 @strtol(ptr, ptr, i32)
define i32 @f(ptr {pa} %p, ptr %s) \{
  {if st then "store i32 0, ptr %p" else ""}
  %r = call i64 @strtol(ptr %s, ptr null, i32 10)
  %v = {if ld then "load i32, ptr %p" else "add i32 0, 0"}
  ret i32 %v
}
define i32 @main() \{
  %e = call ptr @__errno_location()
  %v = call i32 @f(ptr %e, ptr @s)
  ret i32 %v
}
"

-- Without `noalias`, `f` returns `ERANGE`.
#guard runProg (restrictSrc "" true true) == "ret 34"
-- With it, `strtol`'s store breaks the parameter's `noalias`: UB, where the store through `p` came
-- before, and also where the read through `p` comes after.
#guard runProg (restrictSrc "noalias" true true) == "ub"
#guard runProg (restrictSrc "noalias" false true) == "ub"
-- A `noalias` parameter that `f` does not access is not broken.
#guard runProg (restrictSrc "noalias" false false) == "ret 0"

/-! ## The environment's writes (`envErrnoEffect`)

An external call whose `memory(...)` lets it write `errnomem` may write the object, escaped or not,
and under that right alone no other block. -/

/-- A call of an external with `memory(...)` `attrs`, then a read of `rd` (`%e`, `errno`; `@g`, an
escaped global). -/
def extSrc (attrs rd : String) : String := s!"
@g = global i32 7
declare void @ext() {attrs}
declare ptr @__errno_location()
define i32 @main() \{
  call void @ext()
  %e = call ptr @__errno_location()
  %v = load i32, ptr {rd}
  ret i32 %v
}
"

-- The answers: four for `@g`'s bytes (a havoc candidate, escaped), then four for `errno`'s, read
-- whatever the attributes; the first byte of `errno` gets 1 from the answer 3.
#guard runProg (extSrc "memory(errnomem: write)" "%e") (env := [0, 3, 3, 3, 3]) == "ret 1"
-- Under `errnomem: write` alone, `@g` is not written.
#guard runProg (extSrc "memory(errnomem: write)" "@g") (env := [0, 3, 3, 3, 3]) == "ret 7"
-- Without that right, `errno` is not written; under `other: write`, `@g` is.
#guard runProg (extSrc "memory(none)" "%e") (env := [0, 3, 3, 3, 3]) == "ret 0"
#guard runProg (extSrc "memory(write)" "@g") (env := [0, 3, 3, 3, 3]) == "ret 16843015"

end LLVM2Lean.Tests.IR.Sem.Errno
