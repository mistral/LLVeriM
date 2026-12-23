import LLVM2Lean.Frontend.Elab
import LLVM2Lean.IR.Syntax.Wf
import LLVM2Lean.IR.Sem.Exec

/-!
# Tests of the built-in library functions (`LLVM2Lean/IR/Sem/Libc.lean`) and the driver
(`LLVM2Lean/IR/Sem/Exec.lean`)

Whole programs run through the fuelled driver at the zero oracle (the `det` mode), standard output
rebuilt from the output events as the executable does; and the `printf` formatter on its own.
Expected outputs are C's (glibc) and agree with llubi 23.1.3 where llubi implements the conversion.
-/

namespace LLVM2Lean.Tests.IR.Sem.Libc

open LLVM2Lean FVM LLVM2Lean.IR LLVM2Lean.Frontend

/-- Run `main` of `src` with the driver at oracles `o` (the zero oracle by default): how the run
halted. -/
def halt (src : String) (fuel : Nat := 100000) (cfg : SemCfg := {}) (o : Orc := Orc.zero) :
    Except String (Exec.Halt Event MCfg MEnd) := do
  let .ok m := elaborateText src | throw "rejected"
  let .ok () := m.wf | throw "ill-formed"
  let some f := m.funcs.findIdx? (·.name == "main") | throw "no main"
  return (Exec.run cfg m (Exec.callSetup m f []) o (fun () _ _ => ()) fuel ()).1

/-- The events of a halted run. -/
def evsOf : Exec.Halt Event MCfg MEnd → Array Event
  | .done evs _ | .outOfFuel evs _ | .stuck evs => evs

/-- Run `main` of `src` with the driver: the result (or outcome) and standard output, the bytes of
the trace's `out 1` events as Latin-1 characters (`Exec.stdout`). -/
def run (src : String) (fuel : Nat := 100000) (cfg : SemCfg := {}) (o : Orc := Orc.zero) :
    String × String :=
  match halt src fuel cfg o with
  | .error e => (e, "")
  | .ok h =>
    let out := String.ofList ((Exec.stdout (evsOf h)).toList.map fun b => Char.ofNat b.toNat)
    let res := match h with
      | .done _ (.ok (.ret (.int _ (.val x))), _) => s!"ret {x.toNat}"
      | .done _ (.ok _, _) => "ret other"
      | .done _ (.error (.ub _), _) => "ub"
      | .done _ (.error (.exit c), _) => s!"exit {c.toNat}"
      | .done _ (.error .trap, _) => "trap"
      | .done _ (.error (.unsupported w), _) => s!"unsupported: {w}"
      | .done _ (.error (.cut w), _) => s!"cut: {w}"
      | .done _ (.error e, _) => s!"outcome {repr e}"
      | .outOfFuel .. => "timeout"
      | .stuck _ => "stuck"
    (res, out)

/-- The UB message of a run, if it ends in UB. -/
def ubMsg (src : String) (cfg : SemCfg := {}) (o : Orc := Orc.zero) : Option String :=
  match halt src (cfg := cfg) (o := o) with
  | .ok (.done _ (.error (.ub why), _)) => some why
  | _ => none

/-- The trace of the reference run `runAt` of `main` (not the driver). -/
def trace (src : String) : Option (List Event) :=
  match elaborateText src with
  | .ok m =>
    match m.funcs.findIdx? (·.name == "main") with
    | some f => match runAt {} m f [] Orc.zero with
      | .ret l _ => some l
      | _ => none
    | none => none
  | .error _ => none

/-! ## Heap -/

def mallocFree : String := "
declare ptr @malloc(i64)
declare void @free(ptr)
define i32 @main() {
  %p = call ptr @malloc(i64 4)
  store i32 7, ptr %p, align 4
  %v = load i32, ptr %p, align 4
  call void @free(ptr %p)
  ret i32 %v
}"

#guard run mallocFree == ("ret 7", "")

/-- `malloc` returns 16-aligned memory: an `align 16` access is fine. -/
def mallocAlign : String := "
declare ptr @malloc(i64)
define i32 @main() {
  %p = call ptr @malloc(i64 16)
  store i64 1, ptr %p, align 16
  ret i32 0
}"

#guard run mallocAlign == ("ret 0", "")

def doubleFree : String := "
declare ptr @malloc(i64)
declare void @free(ptr)
define i32 @main() {
  %p = call ptr @malloc(i64 4)
  call void @free(ptr %p)
  call void @free(ptr %p)
  ret i32 0
}"

#guard (run doubleFree).1 == "ub"

def useAfterFree : String := "
declare ptr @malloc(i64)
declare void @free(ptr)
define i32 @main() {
  %p = call ptr @malloc(i64 4)
  store i32 1, ptr %p
  call void @free(ptr %p)
  %v = load i32, ptr %p
  ret i32 %v
}"

#guard (run useAfterFree).1 == "ub"

/-- `free(NULL)` is a no-op. -/
def freeNull : String := "
declare void @free(ptr)
define i32 @main() {
  call void @free(ptr null)
  ret i32 3
}"

#guard run freeNull == ("ret 3", "")

/-- Freeing a stack object is UB. -/
def freeStack : String := "
declare void @free(ptr)
define i32 @main() {
  %a = alloca i32
  call void @free(ptr %a)
  ret i32 0
}"

#guard (run freeStack).1 == "ub"

/-- `delete` of `malloc`'d memory: UB by `operator delete`'s precondition (C++ [new.delete.single]:
a block an `operator new` allocated; `malloc` does not call `operator new`, [c.malloc]), a named
target fact of the C++ runtime (`cxx-deallocation`; `Libc.cxxMismatch`). -/
def familyMismatch : String := "
declare ptr @malloc(i64)
declare void @_ZdlPv(ptr)
define i32 @main() {
  %p = call ptr @malloc(i64 4)
  call void @_ZdlPv(ptr %p)
  ret i32 0
}"

/-- The run ends `unsupported` with a reason that contains `needle`. -/
def unsupHas (src needle : String) : Bool :=
  let r := (run src).1
  r.startsWith "unsupported" && (r.splitOn needle).length > 1

#guard (ubMsg familyMismatch).any fun why => (why.splitOn "another allocation family").length > 1

/-- `free` of `new`'d memory: C++ leaves open whether the default `operator new` calls `malloc` and
returns its pointer ([new.delete.single]), and C17 7.22.3.3p2 asks for a pointer `malloc` returned:
`unsupported` (`Libc.cxxUnsettled`). -/
def freeOfNew : String := "
declare ptr @_Znwm(i64)
declare void @free(ptr)
define i32 @main() {
  %p = call ptr @_Znwm(i64 4)
  call void @free(ptr %p)
  ret i32 0
}"

#guard unsupHas freeOfNew "another allocation family"

/-- Check order: LangRef's `nofree` on the parameter decides first (UB either way). -/
def familyMismatchNofree : String := "
declare ptr @malloc(i64)
declare void @_ZdlPv(ptr nofree)
define i32 @main() {
  %p = call ptr @malloc(i64 4)
  call void @_ZdlPv(ptr %p)
  ret i32 0
}"

#guard (ubMsg familyMismatchNofree).any fun why => (why.splitOn "nofree").length > 1

def newDelete : String := "
declare ptr @_Znam(i64)
declare void @_ZdaPv(ptr)
define i32 @main() {
  %p = call ptr @_Znam(i64 8)
  store i64 9, ptr %p
  %v = load i64, ptr %p
  call void @_ZdaPv(ptr %p)
  %r = trunc i64 %v to i32
  ret i32 %r
}"

#guard run newDelete == ("ret 9", "")

/-! ### Sized deallocation (C++14: `_ZdlPvm`, `_ZdaPvm`)

The size must be the one the allocation asked for (C++ [new.delete.single], [new.delete.array]):
any other is UB, by the deallocation functions' precondition (the named target fact
`cxx-deallocation`). The rest is `delete`'s: null is a no-op, a family mismatch is UB where C++
decides it (`Libc.cxxMismatch`) and `unsupported` where it does not (`Libc.cxxUnsettled`). -/

/-- The run ends in UB whose message contains `needle`. -/
def ubHas (src needle : String) : Bool :=
  (ubMsg src).any fun why => (why.splitOn needle).length > 1

/-- `operator delete(p, n)` of an `operator new(n)` block, `operator delete[](p, n)` of an
`operator new[](n)` block, and of null with any size. -/
def sizedDelete (n : Nat) (na : Nat) (nullSize : Nat := 7) : String := s!"
declare ptr @_Znwm(i64)
declare ptr @_Znam(i64)
declare void @_ZdlPvm(ptr, i64)
declare void @_ZdaPvm(ptr, i64)
define i32 @main() \{
  %p = call ptr @_Znwm(i64 4)
  store i32 5, ptr %p
  %v = load i32, ptr %p
  call void @_ZdlPvm(ptr %p, i64 {n})
  %q = call ptr @_Znam(i64 12)
  call void @_ZdaPvm(ptr %q, i64 {na})
  call void @_ZdlPvm(ptr null, i64 {nullSize})
  ret i32 %v
}"

-- The declarations are built-ins, at `void (ptr, i64)` only.
#guard Libc.Fn.ofName? "_ZdlPvm" == some .deleteSized
#guard Libc.Fn.ofName? "_ZdaPvm" == some .deleteArrSized
#guard IR.Decl.builtin? { name := "_ZdlPvm", ty := ⟨[.ptr, .int 64], .void, false⟩ } == some .deleteSized
#guard IR.Decl.builtin? { name := "_ZdlPvm", ty := ⟨[.ptr], .void, false⟩ } == none

#guard run (sizedDelete 4 12) == ("ret 5", "")
#guard run (sizedDelete 4 12 (nullSize := 0)) == ("ret 5", "")
#guard ubHas (sizedDelete 8 12) "of a 4-byte block with size 8"
#guard ubHas (sizedDelete 4 11) "of a 12-byte block with size 11"

/-- `operator new(0)` makes a block of size 0, which `operator delete(p, 0)` frees. -/
def sizedDeleteZero (n : Nat) : String := s!"
declare ptr @_Znwm(i64)
declare void @_ZdlPvm(ptr, i64)
define i32 @main() \{
  %p = call ptr @_Znwm(i64 0)
  call void @_ZdlPvm(ptr %p, i64 {n})
  ret i32 0
}"

#guard run (sizedDeleteZero 0) == ("ret 0", "")
#guard ubHas (sizedDeleteZero 1) "of a 0-byte block with size 1"

/-- A sized `delete` of `new[]`'d memory, at the right size: the default `operator new[](n)` returns
`operator new(n)` ([new.delete.array]), which meets `operator delete`'s precondition on one reading
and not on the other: `unsupported` (`Libc.cxxUnsettled`). -/
def sizedMismatch : String := "
declare ptr @_Znam(i64)
declare void @_ZdlPvm(ptr, i64)
define i32 @main() {
  %p = call ptr @_Znam(i64 4)
  call void @_ZdlPvm(ptr %p, i64 4)
  ret i32 0
}"

#guard unsupHas sizedMismatch "another allocation family"

/-- `delete[]` of `new`'d memory: no `operator new[]` allocated the block, so `operator delete[]`'s
precondition fails ([new.delete.array]): UB (`Libc.cxxMismatch`); `delete` of it is the control. -/
def deleteArrOfNew (dealloc : String) : String := s!"
declare ptr @_Znwm(i64)
declare void @{dealloc}(ptr)
define i32 @main() \{
  %p = call ptr @_Znwm(i64 4)
  call void @{dealloc}(ptr %p)
  ret i32 0
}"

#guard ubHas (deleteArrOfNew "_ZdaPv") "another allocation family"
#guard run (deleteArrOfNew "_ZdlPv") == ("ret 0", "")

/-- `delete` of `malloc`'d memory under a `noreturn` declaration: C++'s UB, whatever `noreturn`
says. -/
def familyNoreturn : String := "
declare ptr @malloc(i64)
declare void @_ZdlPv(ptr) noreturn
define i32 @main() {
  %p = call ptr @malloc(i64 4)
  call void @_ZdlPv(ptr %p)
  ret i32 0
}"

#guard ubHas familyNoreturn "another allocation family"

/-- `free` of `new`'d memory under a `noreturn` declaration: the free is left open (`unsupported`),
but it returns, which `noreturn` makes UB first. -/
def freeOfNewNoreturn : String := "
declare ptr @_Znwm(i64)
declare void @free(ptr) noreturn
define i32 @main() {
  %p = call ptr @_Znwm(i64 4)
  call void @free(ptr %p)
  ret i32 0
}"

#guard ubHas freeOfNewNoreturn "noreturn"

/-- A second sized `delete` of a block, at the right size: a double free. -/
def sizedTwice : String := "
declare ptr @_Znwm(i64)
declare void @_ZdlPvm(ptr, i64)
define i32 @main() {
  %p = call ptr @_Znwm(i64 4)
  call void @_ZdlPvm(ptr %p, i64 4)
  call void @_ZdlPvm(ptr %p, i64 4)
  ret i32 0
}"

#guard ubHas sizedTwice "double free"
-- At a wrong size too: the freed block is `Mem.free`'s double free, decided first.
#guard ubHas (sizedTwice.replace "call void @_ZdlPvm(ptr %p, i64 4)\n  ret" "call void @_ZdlPvm(ptr %p, i64 9)\n  ret")
  "double free"

/-- `delete` of an interior pointer into a `malloc` block: `Mem.free`'s UB, not the family's
`unsupported`. -/
def deleteInterior : String := "
declare ptr @malloc(i64)
declare void @_ZdlPv(ptr)
define i32 @main() {
  %p = call ptr @malloc(i64 8)
  %q = getelementptr i8, ptr %p, i64 4
  call void @_ZdlPv(ptr %q)
  ret i32 0
}"

#guard (ubMsg deleteInterior).isSome

/-- An interior pointer: UB at the free whatever the size. -/
def sizedInterior : String := "
declare ptr @_Znwm(i64)
declare void @_ZdlPvm(ptr, i64)
define i32 @main() {
  %p = call ptr @_Znwm(i64 8)
  %q = getelementptr i8, ptr %p, i64 4
  call void @_ZdlPvm(ptr %q, i64 8)
  ret i32 0
}"

#guard ubHas sizedInterior "free of a pointer that is not the start of its block"

/-! ### A replaced allocation function

A module that defines a replaceable allocation function replaces it (C++
[replacement.functions]). The default sized `operator delete` calls `operator delete(void*)`, the
default `operator delete[]` calls `operator delete`, and the default `operator new[]` calls
`operator new` ([new.delete.single], [new.delete.array]). A built-in that runs such a default
definition would skip the module's replacement, so the call is `unsupported`. -/

/-- The run is `unsupported`, with a reason that contains `needle`. -/
def unsupportedHas (src needle : String) : Bool :=
  let r := (run src).1
  r.startsWith "unsupported" && (r.splitOn needle).length > 1

/-- A replacement `operator delete(void*)` that counts its calls, reached through the sized form:
Clang's `delete new int(1)` under sized deallocation. Natively the program returns 1. -/
def replacedDelete : String := "
@dels = global i32 0
declare ptr @_Znwm(i64)
declare void @_ZdlPvm(ptr, i64)
define void @_ZdlPv(ptr %p) {
  %d = load i32, ptr @dels
  %e = add i32 %d, 1
  store i32 %e, ptr @dels
  ret void
}
define i32 @main() {
  %p = call ptr @_Znwm(i64 4)
  call void @_ZdlPvm(ptr %p, i64 4)
  %r = load i32, ptr @dels
  ret i32 %r
}"

#guard unsupportedHas replacedDelete "@_ZdlPv,"

/-- `operator delete[](void*, size_t)` in a module that defines `operator delete[](void*)` or only
`operator delete(void*)`, and `operator delete[](void*)` in a module that defines
`operator delete(void*)`: the module's `@{defn}` counts its calls; `main` calls `@{callee}` at
`{calleeTy}` with `{args}`. -/
def replacedDeleteArr (defn callee calleeTy args : String) : String := s!"
@dels = global i32 0
declare ptr @_Znam(i64)
declare void @{callee}({calleeTy})
define void @{defn}(ptr %p) \{
  %d = load i32, ptr @dels
  %e = add i32 %d, 1
  store i32 %e, ptr @dels
  ret void
}
define i32 @main() \{
  %p = call ptr @_Znam(i64 8)
  call void @{callee}({args})
  %r = load i32, ptr @dels
  ret i32 %r
}"

#guard unsupportedHas (replacedDeleteArr "_ZdaPv" "_ZdaPvm" "ptr, i64" "ptr %p, i64 8") "@_ZdaPv,"
#guard unsupportedHas (replacedDeleteArr "_ZdlPv" "_ZdaPvm" "ptr, i64" "ptr %p, i64 8") "@_ZdlPv,"
#guard unsupportedHas (replacedDeleteArr "_ZdlPv" "_ZdaPv" "ptr" "ptr %p") "@_ZdlPv,"

/-- A replacement `operator new(size_t)` that counts its calls and returns a static buffer,
reached through `operator new[]`. -/
def replacedNew : String := "
@news = global i32 0
@buf = global [16 x i8] zeroinitializer, align 16
declare ptr @_Znam(i64)
define ptr @_Znwm(i64 %n) {
  %d = load i32, ptr @news
  %e = add i32 %d, 1
  store i32 %e, ptr @news
  ret ptr @buf
}
define i32 @main() {
  %p = call ptr @_Znam(i64 8)
  %r = load i32, ptr @news
  ret i32 %r
}"

#guard unsupportedHas replacedNew "@_Znwm,"

/-- The default unsized scalar form calls no other replaceable function, and the scalar forms call
no array form: a module that replaces `operator delete(void*, size_t)` or `operator delete[](void*)`
still runs the built-in `operator delete(void*)`, and its sized form. The module defines `@{defn}`
at `{defnTy}`; `main` calls `@{callee}` at `{calleeTy}` with `{args}`. -/
def otherReplaced (defn defnTy callee calleeTy args : String) : String := s!"
declare ptr @_Znwm(i64)
declare void @{callee}({calleeTy})
define void @{defn}({defnTy}) \{
  ret void
}
define i32 @main() \{
  %p = call ptr @_Znwm(i64 4)
  call void @{callee}({args})
  ret i32 3
}"

#guard run (otherReplaced "_ZdlPvm" "ptr %p, i64 %n" "_ZdlPv" "ptr" "ptr %p") == ("ret 3", "")
#guard run (otherReplaced "_ZdaPv" "ptr %p" "_ZdlPvm" "ptr, i64" "ptr %p, i64 4") == ("ret 3", "")
#guard run (otherReplaced "_ZdaPv" "ptr %p" "_ZdlPv" "ptr" "ptr %p") == ("ret 3", "")

/-- A replacement `operator new(size_t)` that takes its block from `malloc`, without a replacement
`operator delete`: the default `operator delete` must take the replacement's block ("allocated by
an earlier call to a (possibly replaced) operator new", C++ [new.delete.single]) and frees it, but
the semantics cannot tell it from a block `malloc` made for the module directly, whose `delete` is
UB: `unsupported` (`Module.replaces?`, `Libc.Fn.pairedAllocs`), never the family's UB. `{pre}` runs
before the `delete`, which is declared with `{attr}` on its parameter. The call of `_Znwm` carries
`{site}`: the front end refuses a recognised call of a module-defined `operator new` (`X9`). -/
def replacedNewOnly (pre : String := "") (attr : String := "") (fnAttr : String := "")
    (site : String := " nobuiltin") : String := s!"
declare ptr @malloc(i64)
declare void @_ZdlPv(ptr {attr}) {fnAttr}
define ptr @_Znwm(i64 %n) \{
  %p = call ptr @malloc(i64 %n)
  ret ptr %p
}
define i32 @main() \{
  %p = call ptr @_Znwm(i64 4){site}
{pre}  call void @_ZdlPv(ptr %p)
  ret i32 0
}"

#guard unsupportedHas (replacedNewOnly) "@_Znwm, which its default form calls or whose blocks"
-- Without `nobuiltin` the call is recognised, and the front end refuses the module (`X9`).
#guard match elaborateText (replacedNewOnly (site := "")) with
  | .error e => (e.splitOn "unsupported X9").length > 1
  | .ok _ => false
-- The default `operator delete` frees the block whatever made it: `nofree` on its parameter is UB
-- (LangRef `nofree`), and so is `noreturn`, since it returns; checked first.
#guard ubHas (replacedNewOnly (attr := "nofree")) "nofree"
#guard ubHas (replacedNewOnly (fnAttr := "noreturn")) "noreturn"
-- `delete` of null does nothing: no free to judge, but the call is still the default form's.
#guard unsupportedHas ((replacedNewOnly).replace "call void @_ZdlPv(ptr %p)" "call void @_ZdlPv(ptr null)")
  "@_Znwm,"
-- A poison argument is UB first (`Libc.prelude`).
#guard (run ((replacedNewOnly).replace "call void @_ZdlPv(ptr %p)" "call void @_ZdlPv(ptr poison)")).1 == "ub"
-- A replacement `operator new[]` reaches `delete[]` the same way.
#guard unsupportedHas (((replacedNewOnly).replace "_Znwm" "_Znam").replace "_ZdlPv" "_ZdaPv") "@_Znam,"
-- `free` is not a C++ deallocation: no replacement reaches its family check.
#guard ubHas (((replacedNewOnly).replace "declare void @_ZdlPv(ptr )" "declare void @free(ptr)").replace
  "call void @_ZdlPv(ptr %p)" "call void @free(ptr %p)\n  call void @free(ptr %p)") "double free"

/-- `calloc` zeroes. -/
def callocZero : String := "
declare ptr @calloc(i64, i64)
define i32 @main() {
  %p = call ptr @calloc(i64 4, i64 4)
  %q = getelementptr i32, ptr %p, i64 3
  %v = load i32, ptr %q
  ret i32 %v
}"

#guard run callocZero == ("ret 0", "")

/-- A failing allocation (oracle answer `1`) returns null. -/
example : Libc.allocSucceeds.run ⟨fun _ => 1, fun _ => 0⟩ { mem := Mem.empty } =
    .ret [] (.ok false, { mem := Mem.empty, ticks := ⟨1, 0⟩ }) := rfl

/-- Every other answer succeeds: `0` (the zero oracle) and `2` alike. -/
example : Libc.allocSucceeds.run ⟨fun _ => 0, fun _ => 0⟩ { mem := Mem.empty } =
    .ret [] (.ok true, { mem := Mem.empty, ticks := ⟨1, 0⟩ }) := rfl

example : Libc.allocSucceeds.run ⟨fun _ => 2, fun _ => 0⟩ { mem := Mem.empty } =
    .ret [] (.ok true, { mem := Mem.empty, ticks := ⟨1, 0⟩ }) := rfl

/-- `realloc` grows a block, keeping its contents; the old block is freed. -/
def reallocOk : String := "
declare ptr @malloc(i64)
declare ptr @realloc(ptr, i64)
declare void @free(ptr)
define i32 @main() {
  %p = call ptr @malloc(i64 4)
  store i32 41, ptr %p
  %q = call ptr @realloc(ptr %p, i64 64)
  %v = load i32, ptr %q
  call void @free(ptr %q)
  %r = add i32 %v, 1
  ret i32 %r
}"

#guard run reallocOk == ("ret 42", "")

/-- The old pointer is dead after a successful `realloc`. -/
def reallocOld : String := "
declare ptr @malloc(i64)
declare ptr @realloc(ptr, i64)
define i32 @main() {
  %p = call ptr @malloc(i64 4)
  %q = call ptr @realloc(ptr %p, i64 8)
  store i32 1, ptr %p
  ret i32 0
}"

#guard (run reallocOld).1 == "ub"

/-- `realloc(NULL, n)` is `malloc(n)`; `realloc` of a freed or interior pointer is UB. -/
def reallocNull : String := "
declare ptr @realloc(ptr, i64)
define i32 @main() {
  %q = call ptr @realloc(ptr null, i64 4)
  store i32 5, ptr %q
  %v = load i32, ptr %q
  ret i32 %v
}"

#guard run reallocNull == ("ret 5", "")

def reallocInterior : String := "
declare ptr @malloc(i64)
declare ptr @realloc(ptr, i64)
define i32 @main() {
  %p = call ptr @malloc(i64 8)
  %i = getelementptr i8, ptr %p, i64 4
  %q = call ptr @realloc(ptr %i, i64 16)
  ret i32 0
}"

#guard (run reallocInterior).1 == "ub"

/-! ### `realloc(p, 0)`: glibc's choice (the named target fact `realloc-zero-frees`)

C17 7.22.3p1 leaves a zero size implementation-defined; glibc's manual: "if newsize is zero
`realloc` frees the block and returns `NULL`". So the block is freed (`free`'s checks) and the
result is null, with no `errno` written. -/

/-- `realloc(p, 0)` of a `malloc` block `pre` (IR text run before it), then `post`; returns
whether the result is null (1) unless `post` returns. -/
def reallocZero (pre post : String) (attr : String := "") : String := s!"
declare ptr @malloc(i64)
declare void @free(ptr)
declare ptr @realloc(ptr {attr}, i64)
define i32 @main() \{
  %p = call ptr @malloc(i64 4)
{pre}  %q = call ptr @realloc(ptr %p, i64 0)
{post}  %n = icmp eq ptr %q, null
  %r = zext i1 %n to i32
  ret i32 %r
}"

-- The result is null, and the block is freed: its second free is a double free.
#guard run (reallocZero "" "") == ("ret 1", "")
#guard ubHas (reallocZero "" "  call void @free(ptr %p)\n") "double free"
-- A freed block, or an interior pointer, is UB whatever the size (C17 7.22.3.5p3).
#guard ubHas (reallocZero "  call void @free(ptr %p)\n" "") "double free"
#guard (run ((reallocZero "" "").replace "ptr %p, i64 0" "ptr %i, i64 0" |>.replace
  "  %q = call" "  %i = getelementptr i8, ptr %p, i64 1\n  %q = call")).1 == "ub"
-- It frees, so `nofree` on its parameter is UB (LangRef `nofree`).
#guard ubHas (reallocZero "" "" "nofree") "nofree"
-- No failure: a `memory(...)` without `errnomem: write` lets it run.
#guard run ((reallocZero "" "").replace "declare ptr @realloc(ptr , i64)"
  "declare ptr @realloc(ptr , i64) memory(argmem: readwrite, inaccessiblemem: readwrite)") ==
  ("ret 1", "")
-- `realloc(null, 0)` is `malloc(0)`: a new block (non-null at the zero oracle), freed after.
#guard run ((reallocZero "" "").replace "@realloc(ptr %p, i64 0)" "@realloc(ptr null, i64 0)") ==
  ("ret 0", "")

/-! ## `memcpy`, `memmove`, `memset` (C17: valid pointers even when `n = 0`) -/

/-- A libc call `f(ptr dst, ptr src, i64 n)` after `%p = malloc(8)` and `free(%f)` of another
block, with `@g` a writable 8-byte global: the operands are IR text. -/
def memProg (call : String) : String := s!"
@g = global [8 x i8] zeroinitializer
@c = constant [8 x i8] zeroinitializer
declare ptr @malloc(i64)
declare void @free(ptr)
declare ptr @memcpy(ptr, ptr, i64)
declare ptr @memmove(ptr, ptr, i64)
declare ptr @memset(ptr, i32, i64)
declare void @llvm.memcpy.p0.p0.i64(ptr, ptr, i64, i1)
declare void @llvm.memset.p0.i64(ptr, i8, i64, i1)
define i32 @main() \{
  %p = call ptr @malloc(i64 8)
  %f = call ptr @malloc(i64 8)
  call void @free(ptr %f)
  %end = getelementptr i8, ptr @g, i64 8
  {call}
  %v = load i8, ptr @g
  %r = zext i8 %v to i32
  ret i32 %r
}"

#guard (run (memProg "call ptr @memcpy(ptr null, ptr @g, i64 0)")).1 == "ub"
#guard (run (memProg "call ptr @memcpy(ptr @g, ptr null, i64 0)")).1 == "ub"
#guard (run (memProg "call ptr @memcpy(ptr @g, ptr %f, i64 0)")).1 == "ub"
#guard (run (memProg "call ptr @memmove(ptr %f, ptr @g, i64 0)")).1 == "ub"
#guard (run (memProg "call ptr @memset(ptr null, i32 0, i64 0)")).1 == "ub"
#guard (run (memProg "call ptr @memset(ptr @c, i32 0, i64 0)")).1 == "ub"
-- A one-past-the-end pointer is a valid pointer: `n = 0` is fine.
#guard run (memProg "call ptr @memcpy(ptr %end, ptr @g, i64 0)") == ("ret 0", "")
#guard run (memProg "call ptr @memset(ptr %end, i32 7, i64 0)") == ("ret 0", "")
-- `memcpy` with any overlap, equal ranges included, is UB; `memmove` allows it.
#guard (run (memProg "call ptr @memcpy(ptr @g, ptr @g, i64 4)")).1 == "ub"
#guard (run (memProg "%h = getelementptr i8, ptr @g, i64 2
  call ptr @memcpy(ptr %h, ptr @g, i64 4)")).1 == "ub"
#guard run (memProg "%h = getelementptr i8, ptr @g, i64 4
  call ptr @memcpy(ptr %h, ptr @g, i64 4)") == ("ret 0", "")
#guard run (memProg "call ptr @memset(ptr %p, i32 265, i64 8)
  %h = getelementptr i8, ptr %p, i64 2
  call ptr @memmove(ptr %h, ptr %p, i64 4)
  call ptr @memcpy(ptr @g, ptr %h, i64 1)") == ("ret 9", "")
#guard (run (memProg "call ptr @memset(ptr %p, i32 1, i64 9)")).1 == "ub"
-- The LLVM intrinsics keep LangRef's rule: a zero length is a no-op whatever the pointers.
#guard run (memProg "call void @llvm.memcpy.p0.p0.i64(ptr null, ptr %f, i64 0, i1 false)") ==
  ("ret 0", "")
#guard run (memProg "call void @llvm.memset.p0.i64(ptr null, i8 0, i64 0, i1 false)") ==
  ("ret 0", "")
#guard run (memProg "call void @llvm.memcpy.p0.p0.i64(ptr @g, ptr @g, i64 4, i1 false)") ==
  ("ret 0", "")

/-! ## Declared parameter attributes -/

/-- `free(NULL)` through a `nonnull` declaration: the argument is poison, so UB (the value
`checkAttrs` returns is used). -/
def freeNullNonnull : String := "
declare void @free(ptr nonnull)
define i32 @main() {
  call void @free(ptr null)
  ret i32 3
}"

#guard (run freeNullNonnull).1 == "ub"

/-- An `align 16` declaration with a misaligned argument: poison, so UB. -/
def putsAlign : String := "
@s = private constant [4 x i8] c\"abc\\00\", align 1
declare i32 @puts(ptr align 4096)
define i32 @main() {
  %r = call i32 @puts(ptr @s)
  ret i32 0
}"

#guard (run putsAlign).1 == "ub"

/-- `puts` returns a nonnegative value of the environment's choice, or `EOF` on a write error
(`writeOrFail`): even answer `2 n` gives `(n + 1) mod 2³¹`, odd answers fail. The write's answer is
the second: the first lets the call go on (`outEnd?`). -/
def putsRet : String := "
@s = private constant [3 x i8] c\"hi\\00\"
declare i32 @puts(ptr)
define i32 @main() {
  %r = call i32 @puts(ptr @s)
  ret i32 %r
}"

def putsResult (n : Nat) : Option Int := do
  let .ok m := elaborateText putsRet | none
  let some f := m.funcs.findIdx? (·.name == "main") | none
  match runAt {} m f [] ⟨fun _ => 0, fun i => if i = 0 then 0 else n⟩ with
  | .ret _ (.ok (.ret (.int 32 (.val x))), _) => some x.toInt
  | _ => none

#guard putsResult 0 == some 1
#guard putsResult 82 == some 42
#guard putsResult (2 * (2 ^ 31 - 1)) == some 0
#guard putsResult (2 * (2 ^ 32 + 6)) == some 7
-- A write error: `EOF`.
#guard putsResult 1 == some (-1)
#guard putsResult 41 == some (-1)

/-! ## Output that may not return

An output built-in is not `willreturn` unless declared so (LLVM infers it for none of them), so the
environment may end the program in it or keep it from returning, as for an external call: the UB
after it is not certain once the call is reached, and a target that drops the call before that UB
does not refine. -/

/-- `puts`, then UB, with a first environment answer `k` and zeros after it. -/
def putsThenUb (attrs : String := "") : String := s!"
@s = private constant [3 x i8] c\"hi\\00\"
declare i32 @puts(ptr) {attrs}
define i32 @main() \{
  %r = call i32 @puts(ptr @s)
  %d = sdiv i32 1, 0
  ret i32 %d
}"

def firstAnswer (k : Nat) : Orc := ⟨fun _ => 0, fun i => if i = 0 then k else 0⟩

-- The answer `3` ends the process in the call (a signal: a trap), `4` keeps it from returning for
-- ever; the UB is not reached. The call runs no code of the program, so `2` (an exit, for an
-- external call) lets it go on, as `0` does.
#guard run (putsThenUb) (o := firstAnswer 3) == ("trap", "")
#guard run (putsThenUb) (o := firstAnswer 4) == ("timeout", "")
#guard run (putsThenUb) (o := firstAnswer 2) == ("ub", "hi\n")
#guard run (putsThenUb) == ("ub", "hi\n")
-- Under `willreturn` the same answers return: the write succeeds, then the UB.
#guard run (putsThenUb "willreturn") (o := firstAnswer 3) == ("ub", "hi\n")
#guard run (putsThenUb "willreturn") (o := firstAnswer 2) == ("ub", "hi\n")
#guard run (putsThenUb "willreturn") (o := firstAnswer 4) == ("ub", "hi\n")
-- `putchar` and `printf` alike.
#guard run (putsThenUb |>.replace "declare i32 @puts(ptr)" "declare i32 @putchar(i32)"
  |>.replace "call i32 @puts(ptr @s)" "call i32 @putchar(i32 65)") (o := firstAnswer 3) == ("trap", "")
#guard run (putsThenUb |>.replace "declare i32 @puts(ptr)" "declare i32 @printf(ptr, ...)"
  |>.replace "call i32 @puts(ptr @s)" "call i32 (ptr, ...) @printf(ptr @s)") (o := firstAnswer 3) ==
  ("trap", "")
#guard run (putsThenUb |>.replace "declare i32 @puts(ptr)" "declare i32 @printf(ptr, ...)"
  |>.replace "call i32 @puts(ptr @s)" "call i32 (ptr, ...) @printf(ptr @s)") == ("ub", "hi")

/-! ## Exit and abort -/

def exitCode : String := "
declare void @exit(i32)
define i32 @main() {
  call void @exit(i32 300)
  ret i32 0
}"

#guard run exitCode == ("exit 300", "")

def abortCall : String := "
declare void @abort()
define i32 @main() {
  call void @abort()
  ret i32 0
}"

#guard run abortCall == ("trap", "")

-- `abort` ends the process by `SIGABRT`: the trace's last event is `signaled 6`, as `abort()`'s
-- native death (exit status 134), and nothing follows.
#guard match halt abortCall with
  | .ok h => (evsOf h).back? == some (.signaled 6)
  | .error _ => false
#guard match halt abortCall with
  | .ok h => (evsOf h).toList == [.signaled 6]
  | .error _ => false
-- `std::terminate` and `__assert_fail` end the same way.
#guard match halt (abortCall.replace "@abort" "@_ZSt9terminatev") with
  | .ok h => (evsOf h).back? == some (.signaled 6)
  | .error _ => false

/-- A poison argument to a library function is UB. -/
def poisonArg : String := "
declare void @exit(i32)
define i32 @main() {
  call void @exit(i32 poison)
  ret i32 0
}"

#guard (run poisonArg).1 == "ub"

/-! ## Output -/

def hello : String := "
@s = private constant [6 x i8] c\"hello\\00\"
@f = private constant [13 x i8] c\"%d|%5s|%-3c|\\00\"
declare i32 @puts(ptr)
declare i32 @printf(ptr, ...)
define i32 @main() {
  %a = call i32 @puts(ptr @s)
  %b = call i32 (ptr, ...) @printf(ptr @f, i32 -42, ptr @s, i32 120)
  %r = add i32 %a, %b
  ret i32 %r
}"

-- puts returns 1 (as llubi); printf returns the 16 bytes "-42|hello|x  |".
#guard run hello == ("ret 15", "hello\n-42|hello|x  |")

/-- `%n` stores the count so far into an `int`. -/
def percentN : String := "
@f = private constant [7 x i8] c\"abc%nd\\00\"
declare i32 @printf(ptr, ...)
define i32 @main() {
  %c = alloca i32
  %r = call i32 (ptr, ...) @printf(ptr @f, ptr %c)
  %v = load i32, ptr %c
  ret i32 %v
}"

#guard run percentN == ("ret 3", "abcd")

/-- `%hhn` stores a `signed char`, `%ln` a `long`: only their bytes are written. -/
def percentHhnLn : String := "
@f = private constant [16 x i8] c\"abc%n|%hhn|%ln\\0A\\00\"
declare i32 @printf(ptr, ...)
define i32 @main() {
  %n = alloca i32
  %hh = alloca [2 x i8]
  %l = alloca i64
  %hh1 = getelementptr i8, ptr %hh, i64 1
  store i8 99, ptr %hh1
  %r = call i32 (ptr, ...) @printf(ptr @f, ptr %n, ptr %hh, ptr %l)
  %vn = load i32, ptr %n
  %vh = load i8, ptr %hh
  %vh1 = load i8, ptr %hh1
  %vl = load i64, ptr %l
  %xh = zext i8 %vh to i32
  %xh1 = zext i8 %vh1 to i32
  %tl = trunc i64 %vl to i32
  %a = mul i32 %vn, 1000000
  %b = mul i32 %xh, 10000
  %c = mul i32 %tl, 100
  %ab = add i32 %a, %b
  %abc = add i32 %ab, %c
  %t = add i32 %abc, %xh1
  ret i32 %t
}"

-- n = 3, hh = 4 (its neighbour keeps 99), l = 5.
#guard run percentHhnLn == ("ret 3040599", "abc||\n")

/-- An uninitialised byte in a printed string is UB, tagged `uninit` for the allowlist. -/
def uninitString : String := "
declare i32 @puts(ptr)
define i32 @main() {
  %a = alloca [4 x i8]
  %r = call i32 @puts(ptr %a)
  ret i32 0
}"

#guard (ubMsg uninitString).any (·.contains "uninit")

/-- A stored poison byte is poison, not provably uninitialised: no `uninit` tag (allowlist rule 1
must not excuse it). -/
def poisonString : String := "
declare i32 @puts(ptr)
define i32 @main() {
  %a = alloca [4 x i8]
  store i8 poison, ptr %a
  %r = call i32 @puts(ptr %a)
  ret i32 0
}"

#guard ubMsg poisonString == some "C string: a byte is poison"

/-- `strlen` reads the same way: uninitialised `malloc`'d bytes are tagged `uninit`. -/
def strlenUninit : String := "
declare ptr @malloc(i64)
declare i64 @strlen(ptr)
define i32 @main() {
  %p = call ptr @malloc(i64 4)
  %n = call i64 @strlen(ptr %p)
  ret i32 0
}"

#guard (ubMsg strlenUninit).any (·.contains "uninit")

/-- `strlen` stops at the NUL; the string's length. -/
def strlenOk : String := "
@s = private constant [6 x i8] c\"hello\\00\"
declare i64 @strlen(ptr)
define i32 @main() {
  %n = call i64 @strlen(ptr @s)
  %r = trunc i64 %n to i32
  ret i32 %r
}"

#guard run strlenOk == ("ret 5", "")

/-- `strlen` of a string without NUL in its object is UB. -/
def strlenNonterm : String := "
@s = private constant [2 x i8] c\"ab\"
declare i64 @strlen(ptr)
define i32 @main() {
  %n = call i64 @strlen(ptr @s)
  ret i32 0
}"

#guard (run strlenNonterm).1 == "ub"

/-- P1 cases 3–4: a precision with `%c` or `%p` is UB (C11 7.21.6.1p4: precision is defined only
for `d i o u x X a A e E f F g G s`). -/
def precC : String := "
@f = private constant [6 x i8] c\"%.3c\\0A\\00\"
declare i32 @printf(ptr, ...)
define i32 @main() {
  %r = call i32 (ptr, ...) @printf(ptr @f, i32 97)
  ret i32 0
}"

#guard (run precC).1 == "ub"

def precP : String := "
@f = private constant [6 x i8] c\"%.5p\\0A\\00\"
declare i32 @printf(ptr, ...)
define i32 @main() {
  %r = call i32 (ptr, ...) @printf(ptr @f, ptr null)
  ret i32 0
}"

#guard (run precP).1 == "ub"

/-- P1 cases 5–6: `%.0s` of a null or freed pointer is UB: the argument must point to an array
even when no byte is printed. -/
def prec0Null : String := "
@f = private constant [7 x i8] c\"[%.0s]\\00\"
declare i32 @printf(ptr, ...)
define i32 @main() {
  %r = call i32 (ptr, ...) @printf(ptr @f, ptr null)
  ret i32 0
}"

#guard (run prec0Null).1 == "ub"

def prec0Freed : String := "
@f = private constant [7 x i8] c\"[%.0s]\\00\"
declare ptr @malloc(i64)
declare void @free(ptr)
declare i32 @printf(ptr, ...)
define i32 @main() {
  %p = call ptr @malloc(i64 4)
  store i8 0, ptr %p
  call void @free(ptr %p)
  %r = call i32 (ptr, ...) @printf(ptr @f, ptr %p)
  ret i32 0
}"

#guard (run prec0Freed).1 == "ub"

/-- `%.Ns` of a valid pointer reads at most `N` bytes: no NUL is needed within them, and the
bytes past them are not read (here uninitialised). -/
def precS : String := "
@f = private constant [12 x i8] c\"[%.0s|%.2s]\\00\"
declare ptr @malloc(i64)
declare i32 @printf(ptr, ...)
define i32 @main() {
  %p = call ptr @malloc(i64 4)
  store i16 25960, ptr %p
  %r = call i32 (ptr, ...) @printf(ptr @f, ptr %p, ptr %p)
  ret i32 %r
}"

#guard run precS == ("ret 5", "[|he]")

/-- A string that runs off the end of its object is UB (the load is out of bounds). -/
def unterminated : String := "
@s = private constant [2 x i8] c\"ab\"
declare i32 @puts(ptr)
define i32 @main() {
  %r = call i32 @puts(ptr @s)
  ret i32 0
}"

#guard (run unterminated).1 == "ub"

def missingArg : String := "
@f = private constant [3 x i8] c\"%d\\00\"
declare i32 @printf(ptr, ...)
define i32 @main() {
  %r = call i32 (ptr, ...) @printf(ptr @f)
  ret i32 0
}"

#guard (run missingArg).1 == "ub"

/-- A declaration with a non-C prototype is not the built-in (an ordinary external call). -/
def notBuiltin : String := "
declare i32 @exit(i64)
define i32 @main() {
  %r = call i32 @exit(i64 1)
  ret i32 %r
}"

#guard (run notBuiltin).1.startsWith "unsupported"

/-- P1 case 1: `printf("%f\n", 1L)` passes an `i64` to `%f`: UB, not `0.000000`. -/
def fLong : String := "
@f = private constant [4 x i8] c\"%f\\0A\\00\"
declare i32 @printf(ptr, ...)
define i32 @main() {
  %r = call i32 (ptr, ...) @printf(ptr @f, i64 1)
  ret i32 0
}"

#guard (run fLong).1 == "ub"

/-- P1 case 2: `printf("%ld\n", 1.0)` passes a `double` to `%ld`: UB, not `4607182418800017408`. -/
def ldDouble : String := "
@f = private constant [5 x i8] c\"%ld\\0A\\00\"
declare i32 @printf(ptr, ...)
define i32 @main() {
  %r = call i32 (ptr, ...) @printf(ptr @f, double 1.000000e+00)
  ret i32 0
}"

#guard (run ldDouble).1 == "ub"

/-- The well-typed calls print. -/
def fDouble : String := "
@f = private constant [8 x i8] c\"%f|%ld\\0A\\00\"
declare i32 @printf(ptr, ...)
define i32 @main() {
  %r = call i32 (ptr, ...) @printf(ptr @f, double 1.500000e+00, i64 -3)
  ret i32 %r
}"

#guard run fDouble == ("ret 12", "1.500000|-3\n")

/-! ## Output events -/

/-- `puts(s)` with a two-byte string `s`. -/
def putsProg (str : String) : String := s!"
@s = private constant [3 x i8] c\"{str}\\00\"
declare i32 @puts(ptr)
define i32 @main() \{
  %r = call i32 @puts(ptr @s)
  ret i32 0
}"

-- A built-in's output is in the trace: one `out 1` event with exactly the bytes written, no
-- `extCall`; so programs that print different strings have different traces.
#guard trace (putsProg "hi") == some [.out 1 [104, 105, 10]]
#guard trace (putsProg "hi") != trace (putsProg "yo")

/-- `putchar` writes one byte and returns it; `printf("")` writes nothing and emits no event. -/
def putcharProg : String := "
@e = private constant [1 x i8] zeroinitializer
declare i32 @putchar(i32)
declare i32 @printf(ptr, ...)
define i32 @main() {
  %a = call i32 @putchar(i32 321)
  %b = call i32 (ptr, ...) @printf(ptr @e)
  %r = add i32 %a, %b
  ret i32 %r
}"

#guard trace putcharProg == some [.out 1 [65]]
#guard run putcharProg == ("ret 65", "A")

/-! ## The formatter -/

/-- Format with typed arguments, `none` on UB or unsupported. -/
def fmt (f : String) (args : List Libc.Arg) : Option String :=
  (Libc.format Mem.empty f.toList args).toOption.map fun (cs, _) => String.ofList cs.toList

def i32 (n : Int) : Libc.Arg := (.int 32, .int 32 (.val (BitVec.ofInt 32 n)))
def i64 (n : Int) : Libc.Arg := (.int 64, .int 64 (.val (BitVec.ofInt 64 n)))
/-- A `double` by its bits. -/
def dbl (bits : Nat) : Libc.Arg := (.fp .double, .int 64 (.val (BitVec.ofNat 64 bits)))
/-- A null pointer argument. -/
def nullp : Libc.Arg := (.ptr, .ptr (.val Ptr.null))

#guard fmt "[%5d] [%-5d] [%05d] [%d]" [i32 42, i32 42, i32 42, i32 (-42)] ==
  some "[   42] [42   ] [00042] [-42]"
#guard fmt "[%x] [%X] [%#x] [%o] [%#o]" [i32 255, i32 255, i32 255, i32 8, i32 8] ==
  some "[ff] [FF] [0xff] [10] [010]"
#guard fmt "[%ld] [%lld] [%lu] [%hd] [%hhu]"
    [i64 (-1), i64 (-1234567890123), i64 4000000000, i32 (-2), i32 300] ==
  some "[-1] [-1234567890123] [4000000000] [-2] [44]"
#guard fmt "%u %i %+d % d" [i32 (-1), i32 7, i32 5, i32 5] == some "4294967295 7 +5  5"
-- No signedness in the IR: an integer's bits are printed as the conversion reads them, the IR's one
-- meaning (`Libc.intArg`); C's `printf("%u", -1)` is UB, a C-level assumption (`format-signedness`).
#guard fmt "%u %d" [i32 (-1), i32 3000000000] == some "4294967295 -1294967296"
#guard fmt "%x %X %o %hu %hhu %hhd" [i32 (-1), i32 (-1), i32 (-1), i32 (-1), i32 (-1), i32 (-1)] ==
  some "ffffffff FFFFFFFF 37777777777 65535 255 -1"
#guard fmt "%lu %lx" [i64 (-1), i64 (-1)] == some "18446744073709551615 ffffffffffffffff"
-- The width is the IR's: an argument of another width than the promoted one is UB (§7.21.6.1p9),
-- `%hhd` and `%hd` included, which read an `int`.
#guard (Libc.format Mem.empty "%ld".toList [i32 5]) matches .error (.ub _)
#guard (Libc.format Mem.empty "%lu".toList [i32 (-1)]) matches .error (.ub _)
#guard (Libc.format Mem.empty "%hhd".toList [(.int 8, .int 8 (.val (BitVec.ofInt 8 (-1))))])
  matches .error (.ub _)
#guard (Libc.format Mem.empty "%hd".toList [(.int 16, .int 16 (.val (BitVec.ofInt 16 (-1))))])
  matches .error (.ub _)

/-- `main` calls `printf(@f, arg)` and returns 0; `@f` holds `f`, `n` bytes with its NUL, written
as in LLVM's `c"…"`. -/
def printf1 (f : String) (n : Nat) (arg : String) : String := s!"
@f = private constant [{n} x i8] c\"{f}\"
declare i32 @printf(ptr, ...)
define i32 @main() \{
  %r = call i32 (ptr, ...) @printf(ptr @f, {arg})
  ret i32 0
}"

-- The whole call: `%u` of `i32 -1` is defined and prints what llubi 23.1.3 prints; `%ld` of an
-- `i32` is UB.
#guard run (printf1 "%u\\0A\\00" 4 "i32 -1") == ("ret 0", "4294967295\n")
#guard run (printf1 "%d\\0A\\00" 4 "i32 -1") == ("ret 0", "-1\n")
#guard ubMsg (printf1 "%ld\\0A\\00" 5 "i32 5") ==
  some "printf: an argument does not have the type its conversion requires"
#guard fmt "[%.3d] [%8.3d] [%.0d]" [i32 7, i32 (-7), i32 0] == some "[007] [    -007] []"
#guard fmt "%016llx %llu" [i64 255, i64 (-1)] == some "00000000000000ff 18446744073709551615"
#guard fmt "100%%" [] == some "100%"
#guard fmt "%c%c" [i32 111, i32 107] == some "ok"
-- 3.14159, 1e-5, 0.5, 2.5, 1e100
#guard fmt "[%f] [%e] [%g]" [dbl 0x400921F9F01B866E, dbl 0x3EE4F8B588E368F1, dbl 0x3FE0000000000000] ==
  some "[3.141590] [1.000000e-05] [0.5]"
#guard fmt "%.0f %.0f %.2f %10.3e" [dbl 0x4004000000000000, dbl 0x400C000000000000,
    dbl 0x400921F9F01B866E, dbl 0x400921F9F01B866E] == some "2 4 3.14  3.142e+00"
#guard fmt "%g %g %G" [dbl 0x54B249AD2594C37D, dbl 0x3F1A36E2EB1C432D, dbl 0x412E848000000000] ==
  some "1e+100 0.0001 1E+06"
#guard fmt "%f %f" [dbl 0x7FF0000000000000, dbl 0xFFF8000000000000] == some "inf -nan"
-- UB: invalid specifier, too few arguments, wrong argument width, `#` with `d`.
#guard fmt "%m" [i32 0] == none
#guard fmt "%d %d" [i32 1] == none
#guard fmt "%d" [i64 1] == none
#guard fmt "%#d" [i32 1] == none
#guard (Libc.format Mem.empty "%m".toList [i32 0]) matches .error (.ub _)

-- Argument types (C11 7.21.6.1p9): a float conversion needs a `double`, an integer conversion an
-- integer of the width its length modifier implies, `%s`/`%p`/`%n` a pointer.
#guard (Libc.format Mem.empty "%f".toList [i64 1]) matches .error (.ub _)
#guard (Libc.format Mem.empty "%ld".toList [dbl 0x3FF0000000000000]) matches .error (.ub _)
#guard (Libc.format Mem.empty "%d".toList [dbl 0x3FF0000000000000]) matches .error (.ub _)
#guard (Libc.format Mem.empty "%e".toList [(.fp .float, .int 32 (.val 0))]) matches .error (.ub _)
#guard (Libc.format Mem.empty "%g".toList [(.int 64, .int 64 (.val 0x3FF0000000000000))])
  matches .error (.ub _)
#guard (Libc.format Mem.empty "%s".toList [i64 0]) matches .error (.ub _)
#guard (Libc.format Mem.empty "%p".toList [i64 0]) matches .error (.ub _)
#guard (Libc.format Mem.empty "%n".toList [i64 0]) matches .error (.ub _)
#guard (Libc.format Mem.empty "%c".toList [i64 65]) matches .error (.ub _)
#guard (Libc.format Mem.empty "%a".toList [i32 0]) matches .error (.ub _)
-- `%A` is not run: `format` renders it as nothing and the step refuses it after the call's checks
-- (`deferredConv`).
#guard (Libc.format Mem.empty "%A".toList [dbl 0]) matches .ok _
#guard (Libc.deferredConv "%A".toList [dbl 0]).1.head?.map (·.1) == some "printf: %a"
#guard (Libc.deferredConv "%d %ls".toList [i32 0, i64 0]).1.head?.map (·.1) == some "printf: %ls"
#guard (Libc.deferredConv "%d".toList [i32 0]).1.isEmpty
#guard fmt "%lf %LF" [dbl 0x3FF8000000000000] == none
#guard fmt "%lf|%F" [dbl 0x3FF8000000000000, dbl 0x3FF8000000000000] == some "1.500000|1.500000"
#guard fmt "%p|%6p" [nullp, nullp] == some "(nil)| (nil)"
#guard (Libc.format Mem.empty "%.0c".toList [i32 97]) matches .error (.ub _)
#guard (Libc.format Mem.empty "%.1p".toList [nullp]) matches .error (.ub _)
#guard (Libc.format Mem.empty "%.0s".toList [nullp]) matches .error (.ub _)
#guard (Libc.format Mem.empty "%s".toList [nullp]) matches .error (.ub _)
#guard (Libc.format Mem.empty "%*d".toList [i32 0]) matches .error (.unsupported _)

/-! ## Interpreter-only limits (`SemCfg.heapLimit`, `SemCfg.bulkLimit`) -/

/-- `llvm2lean-run`'s caps, scaled down: a 1000-byte heap, 100-byte bulk steps. -/
def small : SemCfg := { heapLimit := some 1000, bulkLimit := some 100 }

/-- `malloc` over the heap cap returns null (a failure the reference semantics allows anyway);
freeing makes room again. Returns `1` for each non-null result: `0b101`. -/
def heapCap : String := "
declare ptr @malloc(i64)
declare void @free(ptr)
define i32 @main() {
  %a = call ptr @malloc(i64 600)
  %b = call ptr @malloc(i64 600)
  call void @free(ptr %a)
  %c = call ptr @malloc(i64 600)
  %na = icmp ne ptr %a, null
  %nb = icmp ne ptr %b, null
  %nc = icmp ne ptr %c, null
  %xa = zext i1 %na to i32
  %xb = zext i1 %nb to i32
  %xc = zext i1 %nc to i32
  %sb = shl i32 %xb, 1
  %sc = shl i32 %xc, 2
  %r1 = or i32 %xa, %sb
  %r = or i32 %r1, %sc
  ret i32 %r
}"

#guard run heapCap (cfg := small) == ("ret 5", "")
#guard run heapCap == ("ret 7", "")

/-- `operator new` over the heap cap: its failure (`std::bad_alloc`) is not modelled. -/
def newCap : String := "
declare ptr @_Znwm(i64)
define i32 @main() {
  %a = call ptr @_Znwm(i64 2000)
  ret i32 0
}"

#guard (run newCap (cfg := small)).1.startsWith "unsupported"
#guard run newCap == ("ret 0", "")

/-- A libc call or intrinsic over the bulk cap is `unsupported`; under it, it runs. -/
def bulkProg (call : String) : String := s!"
@f = private constant [6 x i8] c\"%200d\\00\"
declare ptr @malloc(i64)
declare ptr @calloc(i64, i64)
declare ptr @realloc(ptr, i64)
declare ptr @memcpy(ptr, ptr, i64)
declare ptr @memmove(ptr, ptr, i64)
declare ptr @memset(ptr, i32, i64)
declare i32 @printf(ptr, ...)
declare void @llvm.memcpy.p0.p0.i64(ptr, ptr, i64, i1)
declare void @llvm.memmove.p0.p0.i64(ptr, ptr, i64, i1)
declare void @llvm.memset.p0.i64(ptr, i8, i64, i1)
define i32 @main() \{
  %p = call ptr @malloc(i64 400)
  %q = call ptr @malloc(i64 400)
  {call}
  ret i32 0
}"

def tooLarge (call : String) : Bool :=
  let (r, _) := run (bulkProg call) (cfg := small)
  r.startsWith "unsupported" && r.endsWith "too large for the interpreter"

#guard tooLarge "call ptr @calloc(i64 2, i64 51)"
#guard tooLarge "call ptr @memset(ptr %p, i32 0, i64 101)"
#guard tooLarge "call ptr @memcpy(ptr %p, ptr %q, i64 101)"
#guard tooLarge "call ptr @memmove(ptr %p, ptr %q, i64 101)"
#guard tooLarge "call ptr @realloc(ptr %p, i64 200)"
-- Over the cap, `realloc`'s UB that the copy does not decide comes first: a return `noreturn`
-- forbids.
#guard (run ((bulkProg "call ptr @realloc(ptr %p, i64 200)").replace
  "declare ptr @realloc(ptr, i64)" "declare ptr @realloc(ptr, i64) noreturn") (cfg := small)).1 ==
  "ub"
#guard tooLarge "call void @llvm.memset.p0.i64(ptr %p, i8 0, i64 101, i1 false)"
#guard tooLarge "call void @llvm.memcpy.p0.p0.i64(ptr %p, ptr %q, i64 101, i1 false)"
#guard tooLarge "call i32 (ptr, ...) @printf(ptr @f, i32 1)"
-- An invalid access over the cap is still UB.
#guard (run (bulkProg "call void @llvm.memset.p0.i64(ptr %p, i8 0, i64 401, i1 false)")
  (cfg := small)).1 == "ub"
#guard (run (bulkProg "call void @llvm.memcpy.p0.p0.i64(ptr %p, ptr %q, i64 401, i1 false)")
  (cfg := small)).1 == "ub"
#guard (run (bulkProg "call ptr @memset(ptr %p, i32 0, i64 401)") (cfg := small)).1 == "ub"

/-- The UB of a run under the bulk cap, when it is the reference run's, message included: over the
cap, the intrinsics and the C library's copies answer the plain operation's decided UB before
their refusal (`Intrinsic.exec`, `Libc.execString`). -/
def capUB (src : String) (o : Orc := Orc.zero) : Option String :=
  if ubMsg src small o == ubMsg src {} o then ubMsg src small o else none

/-- Ranges that overlap in one block: UB for `llvm.memcpy`; `llvm.memmove` allows the overlap. -/
def overlapOne : String := "%r = getelementptr i8, ptr %p, i64 1
  call void @llvm.memcpy.p0.p0.i64(ptr %p, ptr %r, i64 101, i1 false)"
#guard capUB (bulkProg overlapOne) == some "memcpy with overlapping ranges"
#guard tooLarge (overlapOne.replace "llvm.memcpy" "llvm.memmove")

/-- A copy from a dead `alloca` into a live one: at an oracle that places every block at 4096
(`reuse4096`), the live one takes the dead one's addresses and the ranges overlap from different
addresses, UB before the refusal of the dead source's read (`Mem.copySrc`); at the zero oracle the
blocks are disjoint and the copy is refused for its size. -/
def overlapReused : String := "
declare void @llvm.lifetime.end.p0(ptr)
declare void @llvm.memcpy.p0.p0.i64(ptr, ptr, i64, i1)
define i32 @main() {
  %a = alloca [128 x i8], align 8
  call void @llvm.lifetime.end.p0(ptr %a)
  %b = alloca [128 x i8], align 8
  %src = getelementptr i8, ptr %a, i64 2
  call void @llvm.memcpy.p0.p0.i64(ptr %b, ptr %src, i64 101, i1 false)
  ret i32 0
}"
def reuse4096 : Orc := ⟨fun _ => 4096, fun _ => 0⟩
#guard capUB overlapReused reuse4096 == some "memcpy with ranges overlapping in the address space"
#guard (run overlapReused (cfg := small)).1.endsWith "101 bytes: too large for the interpreter"

/-- `@f`, under `memory(...)` `attr`, runs `body` on its arguments `%d` and `%s`, two 400-byte
`malloc` blocks, and its own 400-byte `alloca` `%b`. -/
def capMem (attr body : String) : String := s!"
declare ptr @malloc(i64)
declare ptr @memcpy(ptr, ptr, i64)
declare ptr @memmove(ptr, ptr, i64)
declare void @llvm.memcpy.p0.p0.i64(ptr, ptr, i64, i1)
declare void @llvm.memmove.p0.p0.i64(ptr, ptr, i64, i1)
declare void @llvm.memset.p0.i64(ptr, i8, i64, i1)
define void @f(ptr %d, ptr %s) {attr} \{
  %b = alloca [400 x i8]
  {body}
  ret void
}
define i32 @main() \{
  %p = call ptr @malloc(i64 400)
  %q = call ptr @malloc(i64 400)
  call void @f(ptr %p, ptr %q)
  ret i32 0
}"

def cpyDS : String := "call void @llvm.memcpy.p0.p0.i64(ptr %d, ptr %s, i64 101, i1 false)"
-- A write `memory(argmem: read)` forbids, through the argument; under `argmem: readwrite` the
-- copy runs, and over the cap it is refused.
#guard capUB (capMem "memory(argmem: read)" cpyDS) ==
  some "memory(...): the function writes memory it may not access"
#guard capUB (capMem "memory(argmem: read)" (cpyDS.replace "llvm.memcpy" "llvm.memmove")) ==
  some "memory(...): the function writes memory it may not access"
#guard capUB (capMem "memory(argmem: read)"
    "call void @llvm.memset.p0.i64(ptr %d, i8 0, i64 101, i1 false)") ==
  some "memory(...): the function writes memory it may not access"
#guard run (capMem "memory(argmem: readwrite)" cpyDS) == ("ret 0", "")
#guard (run (capMem "memory(argmem: readwrite)" cpyDS) (cfg := small)).1.endsWith
  "101 bytes: too large for the interpreter"
-- A read only `memory(none)` forbids, into the function's own `alloca`: UB after the access's
-- checks (`poisonInits`), and before the cap's refusal, for the intrinsics and for the C library.
#guard capUB (capMem "memory(none)"
    "call void @llvm.memcpy.p0.p0.i64(ptr %b, ptr %s, i64 101, i1 false)") == some noneReadWhy
#guard capUB (capMem "memory(none)"
    "call void @llvm.memmove.p0.p0.i64(ptr %b, ptr %s, i64 101, i1 false)") == some noneReadWhy
#guard capUB (capMem "memory(none)" "%r = call ptr @memcpy(ptr %b, ptr %s, i64 101)") ==
  some noneReadWhy
#guard capUB (capMem "memory(none)" "%r = call ptr @memmove(ptr %b, ptr %s, i64 101)") ==
  some noneReadWhy
-- The caller's `memory(...)` is judged on the accesses too: a length-0 call touches no argument
-- memory (`Libc.Fn.effectsOn`), and `kindExcluded?` reads only the kinds no block holds.
#guard run (capMem "memory(none)" "%r = call ptr @memcpy(ptr %d, ptr %s, i64 0)") == ("ret 0", "")
#guard run (capMem "memory(argmem: none)" "%r = call ptr @memmove(ptr %d, ptr %s, i64 0)") ==
  ("ret 0", "")
#guard run (capMem "memory(argmem: read)" "%r = call ptr @memcpy(ptr %d, ptr %s, i64 0)") ==
  ("ret 0", "")
#guard run (bulkProg "call ptr @calloc(i64 2, i64 50)") (cfg := small) == ("ret 0", "")
#guard run (bulkProg "call ptr @memset(ptr %p, i32 0, i64 100)") (cfg := small) == ("ret 0", "")
#guard run (bulkProg "call ptr @realloc(ptr %p, i64 50)") (cfg := small) == ("ret 0", "")
-- `calloc` over the heap cap fails (null) before any byte is written: not `unsupported`.
#guard run (bulkProg "call ptr @calloc(i64 1, i64 1099511627776)") (cfg := small) == ("ret 0", "")
-- In the reference semantics there is no cap.
#guard (run (bulkProg "call i32 (ptr, ...) @printf(ptr @f, i32 1)")).2.length == 200
#guard (Libc.format Mem.empty "%100d".toList [i32 1] (bulk := some 100)) matches .ok _

/-! Over the bulk cap, a `printf` conversion is one the semantics does not run (`deferredWhy?`):
`format` checks it without its width and precision (`Spec.capped`) and renders it as nothing, so
the UB the call decides comes before the refusal: the conversion's own, a missing argument, a later
conversion's, the accesses', a return `noreturn` forbids. -/

#guard ((Libc.format Mem.empty "%.200d|".toList [i32 1] (bulk := some 100)).toOption.map
  (·.1.toList)) == some ['|']
#guard (Libc.deferredConv "%d %200d".toList [i32 0, i32 0] (some 100)).1 ==
  [("printf: a field width or precision too large for the interpreter", true)]
#guard (Libc.deferredConv "%.200s".toList [nullp] (some 100)).1.map (·.2) == [false]
#guard (Libc.deferredConv "%200d".toList [i32 0]).1.isEmpty
#guard (Libc.format Mem.empty "%#200d".toList [i32 1] (bulk := some 100)) matches .error (.ub _)
#guard (Libc.format Mem.empty "%.200c".toList [i32 97] (bulk := some 100)) matches .error (.ub _)
#guard (Libc.format Mem.empty "%200n".toList [nullp] (bulk := some 100)) matches .error (.ub _)
#guard (Libc.format Mem.empty "%200d".toList [] (bulk := some 100)) matches .error (.ub _)
#guard (Libc.format Mem.empty "%200d %q".toList [i32 1, i32 1] (bulk := some 100))
  matches .error (.ub _)

/-- `@g`, under the function attributes `attrs`, calls `printf` with the format `f` (plain
characters) and the arguments `args`; `%x` is `@g`'s parameter, an `i32` of `main` holding `0`,
and `%l` an `i32` of `@g`'s own. -/
def printfCap (f args : String) (attrs : String := "") (decl : String := "") : String := s!"
@f = private constant [{f.length + 1} x i8] c\"{f}\\00\"
declare i32 @printf(ptr, ...){decl}
define void @g(ptr %x) {attrs} \{
  %l = alloca i32, align 4
  %r = call i32 (ptr, ...) @printf(ptr @f{args})
  ret void
}
define i32 @main() \{
  %a = alloca i32, align 4
  store i32 0, ptr %a, align 4
  call void @g(ptr %a)
  ret i32 0
}"

#guard (run (printfCap "%200d" ", i32 1") (cfg := small)).1 ==
  "unsupported: printf: a field width or precision too large for the interpreter"
#guard run (printfCap "%200d" ", i32 1") == ("ret 0", "".pushn ' ' 199 ++ "1")
-- The conversion's own UB, a missing argument, a later conversion's: the reference run's.
#guard capUB (printfCap "%#200d" ", i32 1") == some "printf: `#` flag with %d"
#guard capUB (printfCap "%.200c" ", i32 97") == some "printf: a precision with %c"
#guard capUB (printfCap "%200d" "") == some "printf: fewer arguments than conversions"
#guard capUB (printfCap "%200d%s" ", i32 1, ptr null") == some "null pointer dereference"
-- The accesses': a `%n` store `memory(...)` forbids, a `%s` read of bytes it reads as poison
-- (`argmem: write`), a `%s` read under the right `none` (`noneReadWhy`).
#guard capUB (printfCap "%n%200d" ", ptr %x, i32 1" "memory(read, inaccessiblemem: readwrite)") ==
  some "memory(...): the function writes memory it may not access"
#guard capUB (printfCap "%200d%s" ", i32 1, ptr %x"
    "memory(read, argmem: write, inaccessiblemem: readwrite)") == some "C string: a byte is poison"
#guard capUB (printfCap "%200d%s" ", i32 1, ptr %x"
    "memory(read, argmem: none, inaccessiblemem: readwrite)") == some noneReadWhy
-- A `%n` after it stores a count that is no standard's: the call is refused, after the accesses'
-- checks, which judge none that depends on it.
#guard capUB (printfCap "%200d%n" ", i32 1, ptr %x" "memory(read, inaccessiblemem: readwrite)") ==
  some "memory(...): the function writes memory it may not access"
#guard (run (printfCap "%200d%n" ", i32 1, ptr %x") (cfg := small)).1 ==
  "unsupported: printf: a field width or precision too large for the interpreter"
-- A return `noreturn` forbids.
#guard (run (printfCap "%200d" ", i32 1" (decl := " noreturn")) (cfg := small)).1 == "ub"
-- In the reference semantics too, a read only a right `none` forbids is UB before the refusal of a
-- conversion the semantics does not run (`%a`) or of `%n` under `memory(argmem: read)`, and so is a
-- return `noreturn` forbids; a `%n` after `%a` is refused after the accesses' checks (its own
-- store's), and a `%s` after them is not read.
def noneArg : String := "memory(read, argmem: none, inaccessiblemem: readwrite)"
def readArg : String := " memory(read, inaccessiblemem: readwrite)"
#guard ubMsg (printfCap "%a%s" ", double 1.0, ptr %x" noneArg) == some noneReadWhy
#guard ubMsg (printfCap "%a%n%s" ", double 1.0, ptr %l, ptr %x" noneArg) == none
#guard ubMsg (printfCap "%a%n" ", double 1.0, ptr %x" "memory(read, inaccessiblemem: readwrite)") ==
  some "memory(...): the function writes memory it may not access"
#guard (run (printfCap "%n%s" ", ptr %x, ptr %x" "" readArg)).1 ==
  "unsupported: printf: a format with %n under memory(argmem: read)"
#guard ubMsg (printfCap "%n%s" ", ptr %l, ptr %x" noneArg readArg) == some noneReadWhy
#guard ubMsg (printfCap "%n%s" ", ptr %x, ptr %x" "" (" noreturn" ++ readArg)) ==
  some "@printf returned, but is noreturn"


/-! ## Output may fail (C17 7.21.7.10p3, 7.21.7.8p3, 7.21.6.3p3) -/

/-- The oracle whose environment answers are `l`, then `0`. At an output call the first answer lets
the call go on (`0`, `outEnd?`), the second is the write's (`writeOrFail`). -/
def envOrc (l : List Nat) : Orc := { Orc.zero with env := fun i => l.getD i 0 }

/-- `puts`, then UB on its error path (`if (puts(s) == EOF) *(int*)0 = 1;`). -/
def putsErr : String := "
@s = private constant [3 x i8] c\"hi\\00\"
declare i32 @puts(ptr)
define i32 @main() {
  %r = call i32 @puts(ptr @s)
  %e = icmp eq i32 %r, -1
  br i1 %e, label %bad, label %ok
bad:
  store i32 1, ptr null
  ret i32 1
ok:
  ret i32 0
}"

#guard run putsErr == ("ret 0", "hi\n")
-- Write answer `1`: a write error with nothing written; the error path's UB is reached.
#guard (run putsErr (o := envOrc [0, 1])).1 == "ub"
-- Write answer `2 · 2 + 1`: the prefix `hi` was written before the error.
#guard run putsErr (o := envOrc [0, 5]) == ("ub", "hi")
-- A failed write is still an output event (an I/O interaction), even when nothing is written.
#guard (match halt putsErr (o := envOrc [0, 1]) with
  | .ok h => (evsOf h).toList == [.out 1 []] | _ => false)

/-- `n = printf(...); buf[n] = 0;` with `n` negative on an output error. -/
def printfErr : String := "
@f = private constant [4 x i8] c\"abc\\00\"
declare i32 @printf(ptr, ...)
define i32 @main() {
  %buf = alloca [8 x i8]
  %n = call i32 (ptr, ...) @printf(ptr @f)
  %i = sext i32 %n to i64
  %p = getelementptr inbounds i8, ptr %buf, i64 %i
  store i8 0, ptr %p
  ret i32 %n
}"

#guard run printfErr == ("ret 3", "abc")
#guard (run printfErr (o := envOrc [0, 1])).1 == "ub"

def putcharErr : String := "
declare i32 @putchar(i32)
define i32 @main() {
  %r = call i32 @putchar(i32 65)
  ret i32 %r
}"

#guard run putcharErr == ("ret 65", "A")
#guard run putcharErr (o := envOrc [0, 1]) == (s!"ret {2 ^ 32 - 1}", "")
-- Nothing to print cannot fail (LLVM folds `printf("")`): the answer is read but ignored.
#guard run (printfErr.replace "c\"abc\\00\"" "c\"\\00\\00\\00\\00\"") (o := envOrc [0, 1]) == ("ret 0", "")

/-! ## Attributes on built-ins are claims about C17's behaviour -/

/-- A declaration's return attribute applies to a built-in's result: `malloc(-1)` returns null,
which `nonnull` makes poison (UB at the branch), and `nonnull noundef` makes UB at once. -/
def mallocNonnull (attrs : String) : String := s!"
declare {attrs} ptr @malloc(i64)
define i32 @main() \{
  %p = call ptr @malloc(i64 -1)
  %z = icmp eq ptr %p, null
  br i1 %z, label %a, label %b
a:
  ret i32 1
b:
  ret i32 2
}"

#guard (run (mallocNonnull "")).1 == "ret 1"
#guard (run (mallocNonnull "nonnull")).1 == "ub"
-- The declaration's return attributes are checked in the caller, in one check with the call
-- site's (`Code.retAttrs`, `callResult`): the message names the call result.
#guard ubMsg (mallocNonnull "nonnull noundef") == some "call result violates noundef"

/-- `malloc(4)` under a declared `dereferenceable`: checked as a read of that many bytes of the
result, its UB named after the attribute, then the access rule (`checkDerefBytes`). -/
def mallocDeref (attrs : String) : String := s!"
declare {attrs} ptr @malloc(i64)
define i32 @main() \{
  %p = call ptr @malloc(i64 4)
  ret i32 0
}"

#guard (run (mallocDeref "dereferenceable(4)")).1 == "ret 0"
#guard ubMsg (mallocDeref "dereferenceable(8)") ==
  some "call result violates dereferenceable(8): out-of-bounds access"
#guard ubMsg (mallocDeref "dereferenceable_or_null(8)") ==
  some "call result violates dereferenceable_or_null(8): out-of-bounds access"

/-- A built-in under function attributes of its declaration. -/
def declAttrs (decl call : String) : String := s!"
{decl}
define i32 @main() \{
  %p = call ptr @malloc(i64 4)
  {call}
  ret i32 0
}
declare ptr @malloc(i64)"

-- `noreturn` on a built-in that returns.
#guard (run (declAttrs "declare void @free(ptr) noreturn" "call void @free(ptr %p)")).1 == "ub"
-- `willreturn` on `exit`.
#guard (run (declAttrs "declare void @exit(i32) willreturn" "call void @exit(i32 3)")).1 == "ub"
#guard run (declAttrs "declare void @exit(i32)" "call void @exit(i32 3)") == ("exit 3", "")
-- `memory(none)` on `free`, `memory(argmem: read)` on `memset`'s writes.
#guard (run (declAttrs "declare void @free(ptr) memory(none)" "call void @free(ptr %p)")).1 == "ub"
#guard (run (declAttrs "declare ptr @memset(ptr, i32, i64) memory(argmem: read)"
  "%q = call ptr @memset(ptr %p, i32 0, i64 4)")).1 == "ub"
#guard (run (declAttrs "declare ptr @memset(ptr, i32, i64) memory(argmem: write)"
  "%q = call ptr @memset(ptr %p, i32 0, i64 4)")).1 == "ret 0"
-- `memory(...)` is judged on the accesses made, the built-in's row an upper bound
-- (`Libc.Fn.effectsOn`): a length-bounded built-in of length 0 accesses no argument memory, so
-- no `memory(...)` excludes it. Length 0 under `argmem: read` or `none`, and the read of the
-- source under `argmem: write`, were UB or `unsupported` on the row alone.
#guard run (declAttrs "declare ptr @memset(ptr, i32, i64) memory(argmem: read)"
  "%q = call ptr @memset(ptr %p, i32 0, i64 0)") == ("ret 0", "")
#guard run (declAttrs "declare ptr @memset(ptr, i32, i64) memory(none)"
  "%q = call ptr @memset(ptr %p, i32 0, i64 0)") == ("ret 0", "")
#guard run (declAttrs "declare ptr @memcpy(ptr, ptr, i64) memory(argmem: read)"
  "%q = call ptr @memcpy(ptr %p, ptr %p, i64 0)") == ("ret 0", "")
#guard run (declAttrs "declare ptr @memcpy(ptr, ptr, i64) memory(none)"
  "%q = call ptr @memcpy(ptr %p, ptr %p, i64 0)") == ("ret 0", "")
#guard run (declAttrs "declare ptr @memcpy(ptr, ptr, i64) memory(argmem: write)"
  "%q = call ptr @memcpy(ptr %p, ptr %p, i64 0)") == ("ret 0", "")
#guard run (declAttrs "declare ptr @memmove(ptr, ptr, i64) memory(argmem: read)"
  "%q = call ptr @memmove(ptr %p, ptr %p, i64 0)") == ("ret 0", "")
#guard run (declAttrs "declare void @bzero(ptr, i64) memory(argmem: read)"
  "call void @bzero(ptr %p, i64 0)") == ("ret 0", "")
#guard run (declAttrs "declare ptr @__memcpy_chk(ptr, ptr, i64, i64) memory(argmem: read)"
  "%q = call ptr @__memcpy_chk(ptr %p, ptr %p, i64 0, i64 4)") == ("ret 0", "")
#guard run (declAttrs "declare ptr @__memset_chk(ptr, i32, i64, i64) memory(none)"
  "%q = call ptr @__memset_chk(ptr %p, i32 0, i64 0, i64 4)") == ("ret 0", "")
-- A call that accesses bytes stays judged: length 4, and every other built-in's row.
#guard (run (declAttrs "declare ptr @memcpy(ptr, ptr, i64) memory(argmem: read)"
  "%q = call ptr @memcpy(ptr %p, ptr %p, i64 4)")).1 == "ub"
#guard (run (declAttrs "declare void @bzero(ptr, i64) memory(argmem: read)"
  "call void @bzero(ptr %p, i64 4)")).1 == "ub"
#guard (run (declAttrs "declare ptr @__memcpy_chk(ptr, ptr, i64, i64) memory(none)"
  "%q = call ptr @__memcpy_chk(ptr %p, ptr %p, i64 4, i64 4)")).1 == "ub"
-- `nofree` on the function or on the argument of a deallocation; not for a null pointer. LangRef
-- gives a function's `nofree` no consequence, but LLVM 23.1.6 reads the memory as never freed: UB
-- (`StG.fnNofreeOnly`, it was `unsupported`; docs: readings of LangRef, "Frees only a function's
-- nofree forbids"); the parameter's is UB too.
#guard ubHas (declAttrs "declare void @free(ptr) nofree" "call void @free(ptr %p)")
  "nofree: a function frees memory that existed when it was called"
#guard (run (declAttrs "declare void @free(ptr nofree)" "call void @free(ptr %p)")).1 == "ub"
#guard (run (declAttrs "declare void @free(ptr) nofree" "call void @free(ptr null)")).1 == "ret 0"
-- `readonly` on the destination `memcpy` writes, `writeonly` on the source it reads; at length 0
-- it writes and reads no byte (`Libc.Fn.argEffectOn`), so neither is broken.
#guard (run (declAttrs "declare ptr @memcpy(ptr readonly, ptr, i64)"
  "%q = call ptr @memcpy(ptr %p, ptr %p, i64 4)")).1 == "ub"
#guard (run (declAttrs "declare ptr @memcpy(ptr, ptr writeonly, i64)"
  "%q = call ptr @memcpy(ptr %p, ptr %p, i64 4)")).1 == "ub"
#guard run (declAttrs "declare ptr @memcpy(ptr readonly, ptr, i64)"
  "%q = call ptr @memcpy(ptr %p, ptr %p, i64 0)") == ("ret 0", "")
#guard run (declAttrs "declare ptr @memcpy(ptr, ptr writeonly, i64)"
  "%q = call ptr @memcpy(ptr %p, ptr %p, i64 0)") == ("ret 0", "")
#guard run (declAttrs "declare ptr @memset(ptr readonly, i32, i64)"
  "%q = call ptr @memset(ptr %p, i32 0, i64 0)") == ("ret 0", "")
#guard (run (declAttrs "declare ptr @memset(ptr readonly, i32, i64)"
  "%q = call ptr @memset(ptr %p, i32 0, i64 4)")).1 == "ub"
-- `readnone` on a pointer the call does not touch at length 0.
#guard run (declAttrs "declare ptr @memcpy(ptr readnone, ptr readnone, i64)"
  "%q = call ptr @memcpy(ptr %p, ptr %p, i64 0)") == ("ret 0", "")
-- `returned` holds of `memcpy`'s destination, not of its source: a `returned` the built-in breaks
-- is UB, LLVM 23.1.6's reading (InstCombine replaces the call's result by the argument; docs:
-- readings of LangRef, "A result other than the returned argument"), judged in the caller after its
-- checks of the result (`CalleeLate.retdBad`).
#guard (run (declAttrs "declare ptr @memcpy(ptr, ptr returned, i64)"
  "%s = getelementptr i8, ptr %p, i64 1\n  %q = call ptr @memcpy(ptr %p, ptr %s, i64 0)")).1 ==
  "ub"
#guard (run (declAttrs "declare ptr @memcpy(ptr returned, ptr, i64)"
  "%s = getelementptr i8, ptr %p, i64 1\n  %q = call ptr @memcpy(ptr %p, ptr %s, i64 0)")).1 ==
  "ret 0"
#guard (run (declAttrs "declare ptr @memmove(ptr returned, ptr, i64)"
  "%q = call ptr @memmove(ptr %p, ptr %p, i64 0)")).1 == "ret 0"

/-! ## libc functions need objects in their lifetime (C17 6.2.4p2) -/

/-- `memcpy`/`memmove` from a dead alloca, of `n` bytes. -/
def deadSrc (fn : String) (n : Nat) : String := s!"
declare ptr @{fn}(ptr, ptr, i64)
declare void @llvm.lifetime.start.p0(ptr)
declare void @llvm.lifetime.end.p0(ptr)
define i32 @main() \{
  %buf = alloca [4 x i8], align 4
  %dst = alloca [4 x i8]
  call void @llvm.lifetime.start.p0(ptr %buf)
  store i32 1, ptr %buf
  call void @llvm.lifetime.end.p0(ptr %buf)
  %r = call ptr @{fn}(ptr %dst, ptr %buf, i64 {n})
  ret i32 0
}"

#guard (run (deadSrc "memcpy" 4)).1 == "ub"
#guard (run (deadSrc "memcpy" 0)).1 == "ub"
#guard (run (deadSrc "memmove" 4)).1 == "ub"
#guard (run (deadSrc "memmove" 0)).1 == "ub"
-- Alive, the same copy is defined.
#guard (run ((deadSrc "memcpy" 4).replace "call void @llvm.lifetime.end.p0(ptr %buf)" "")).1 ==
  "ret 0"
-- `strlen` of a dead string.
#guard (run "
declare i64 @strlen(ptr)
declare void @llvm.lifetime.start.p0(ptr)
declare void @llvm.lifetime.end.p0(ptr)
define i32 @main() {
  %buf = alloca [4 x i8], align 4
  call void @llvm.lifetime.start.p0(ptr %buf)
  store i32 0, ptr %buf
  call void @llvm.lifetime.end.p0(ptr %buf)
  %r = call i64 @strlen(ptr %buf)
  ret i32 0
}").1 == "ub"


/-! ## Exit handlers (`__cxa_atexit`; C17 7.22.4.4, Itanium ABI §3.3.5) -/

/-- Two handlers registered by `main`, which then ends with `ending`. -/
def atexitProg (ending : String) (extra : String := "") : String := s!"
@a = private constant [2 x i8] c\"a\\00\"
@b = private constant [2 x i8] c\"b\\00\"
@__dso_handle = external hidden global i8
declare i32 @__cxa_atexit(ptr, ptr, ptr)
declare i32 @puts(ptr)
declare void @exit(i32)
declare void @abort()
define void @h(ptr %s) \{
  %r = call i32 @puts(ptr %s)
  ret void
}
{extra}
define i32 @main() \{
  %1 = call i32 @__cxa_atexit(ptr @h, ptr @a, ptr @__dso_handle)
  %2 = call i32 @__cxa_atexit(ptr @h, ptr @b, ptr @__dso_handle)
  {ending}
}"

-- Returning from `main` runs them, latest first; so does `exit`; `abort` runs none.
#guard run (atexitProg "ret i32 7") == ("ret 7", "b\na\n")
#guard run (atexitProg "call void @exit(i32 3)\n  ret i32 0") == ("exit 3", "b\na\n")
#guard run (atexitProg "call void @abort()\n  ret i32 0") == ("trap", "")
-- A handler registered during exit processing runs next (C17 7.22.4.4p3).
#guard run (atexitProg "%3 = call i32 @__cxa_atexit(ptr @g, ptr @b, ptr @__dso_handle)\n  ret i32 0"
  "define void @g(ptr %s) {\n  %1 = call i32 @__cxa_atexit(ptr @h, ptr %s, ptr @__dso_handle)\n  ret void\n}")
  == ("ret 0", "b\nb\na\n")
-- `exit` from a handler: exit processing has begun (C17 7.22.4.4p2).
#guard (run (atexitProg "%3 = call i32 @__cxa_atexit(ptr @x, ptr @b, ptr @__dso_handle)\n  ret i32 0"
  "define void @x(ptr %s) {\n  call void @exit(i32 1)\n  ret void\n}")).1 == "ub"
-- A handler that is not a `void (ptr)` function.
#guard (run (atexitProg "%3 = call i32 @__cxa_atexit(ptr @a, ptr @b, ptr @__dso_handle)\n  ret i32 0")).1
  == "ub"

/-- A handler frees a block `main` allocated before calling `exit`, declared with `attr`. A handler
is a callback of `exit`'s frame: `exit`'s limits judge it (`beginExit`, `Act.pushExt`), and under a
`nofree` `exit` its free of a block that existed when exit processing began cuts the run (the named
assumption `callbacks-within-attributes`, `StG.extFreeCut?`), after the free's own checks. The cut
comes before the refusals that would otherwise apply (a handler not declared `nofree`,
`callbackRefused?`; one declared `nofree`, at the free, `StG.fnNofreeOnly`: LangRef gives a
function's `nofree` no consequence, `c46feed:2435-2450`): the run is none the environment makes. -/
def exitFree (attr : String) : String := s!"
@__dso_handle = external hidden global i8
declare i32 @__cxa_atexit(ptr, ptr, ptr)
declare ptr @malloc(i64)
declare void @free(ptr)
declare void @exit(i32) {attr}
define void @h(ptr %p) \{
  call void @free(ptr %p)
  ret void
}
define i32 @main() \{
  %p = call ptr @malloc(i64 4)
  %1 = call i32 @__cxa_atexit(ptr @h, ptr %p, ptr @__dso_handle)
  call void @exit(i32 3)
  ret i32 0
}"

#guard (run (exitFree "nofree")).1 == "cut: callbacks-within-attributes: a callback frees memory \
  that existed when the nofree external was called"
#guard (run ((exitFree "nofree").replace "define void @h(ptr %p)" "define void @h(ptr %p) nofree")).1
  |>.startsWith "cut: callbacks-within-attributes: a callback frees memory that existed"
#guard (run (exitFree "")).1 == "exit 3"
-- A handler's `seq_cst` fence under a `nosync` `exit`. This module runs no other thread
-- (`Module.mayRunThreads`: no environment frame, no `pthread_create`), so the callback cut
-- (`StG.extSyncCut?`) does not apply and the run goes on to `exit 3`, as the control without
-- `nosync` does.
#guard (run ((exitFree "nosync").replace "call void @free(ptr %p)" "fence seq_cst")).1 == "exit 3"
#guard (run ((exitFree "").replace "call void @free(ptr %p)" "fence seq_cst")).1 == "exit 3"
-- Control: a block the handler makes is new to exit processing, and its free breaks nothing.
#guard (run ((exitFree "nofree").replace "call void @free(ptr %p)"
  "%n = call ptr @malloc(i64 4)\n  call void @free(ptr %n)")).1 == "exit 3"

/-- A Meyers singleton whose destructor stores through null: UB at exit, whatever the registration's
attributes say (`nocallback` concerns the registration call only). -/
def meyers : String := "
%struct.S = type { ptr }
@_ZZ3getvE1s = internal global %struct.S zeroinitializer
@__dso_handle = external hidden global i8
define void @_ZN1SD2Ev(ptr %this) {
  %p = load ptr, ptr %this
  store i32 1, ptr %p
  ret void
}
declare i32 @__cxa_atexit(ptr, ptr, ptr) nounwind nocallback memory(inaccessiblemem: readwrite)
define ptr @get() {
  %r = call i32 @__cxa_atexit(ptr @_ZN1SD2Ev, ptr @_ZZ3getvE1s, ptr @__dso_handle)
  ret ptr @_ZZ3getvE1s
}
define i32 @main() {
  %s = call ptr @get()
  ret i32 0
}"

#guard (run meyers).1 == "ub"
-- The thread-local and shared-object variants are not modelled.
#guard (run (meyers.replace "__cxa_atexit" "__cxa_thread_atexit")).1.startsWith "unsupported"
#guard (run "
declare void @__cxa_finalize(ptr)
define i32 @main() {
  call void @__cxa_finalize(ptr null)
  ret i32 0
}").1.startsWith "unsupported"
-- `nocallback` on `exit` while handlers are registered: they are callbacks.
#guard (run ((atexitProg "call void @exit(i32 3)\n  ret i32 0").replace "declare void @exit(i32)"
  "declare void @exit(i32) nocallback")).1 == "ub"


/-! ## The active functions' limits bind the built-ins -/

/-- `@h` (attributes `attrs`) frees the block `main` allocated, then copies between globals. -/
def limitLibc (attrs : String) (body : String) : String := s!"
@a = global i32 1
@b = global i32 2
declare ptr @malloc(i64)
declare void @free(ptr)
declare ptr @memcpy(ptr, ptr, i64)
define void @h(ptr %p) {attrs} \{
  {body}
  ret void
}
define i32 @main() \{
  %p = call ptr @malloc(i64 4)
  call void @h(ptr %p)
  ret i32 0
}"

#guard (run (limitLibc "" "call void @free(ptr %p)")).1 == "ret 0"
#guard ubHas (limitLibc "nofree" "call void @free(ptr %p)")
  "nofree: a function frees memory that existed when it was called"
-- Its own allocation it may free.
#guard (run (limitLibc "nofree" "%q = call ptr @malloc(i64 4)\n  call void @free(ptr %q)")).1 ==
  "ret 0"
#guard (run (limitLibc "" "%r = call ptr @memcpy(ptr @a, ptr @b, i64 4)")).1 == "ret 0"
#guard (run (limitLibc "memory(none)" "%r = call ptr @memcpy(ptr @a, ptr @b, i64 4)")).1 == "ub"
#guard (run (limitLibc "memory(read)" "%r = call ptr @memcpy(ptr @a, ptr @b, i64 4)")).1 == "ub"

/-! ## The driver -/

/-- Out of fuel: a timeout, not a hang. -/
def spin : String := "
define i32 @main() {
  br label %l
l:
  br label %l
}"

#guard (run spin 1000).1 == "timeout"

/-! ## `dead_on_return(N)` in C++ destructors

Clang `-O1` puts `dead_on_return(sizeof T)` on every destructor's `this`. Forward destruction of
contiguous subobjects (a non-virtual base before a virtual one, `vb.cpp`; an array destroyed in
order, `v_fwd.cpp`) is defined: the attribute poisons `[p, p + N)` only, not the whole rest of the
block. -/

def vbO1 : String := include_str "calls/vb.O1.ll"
def vFwdO1 : String := include_str "calls/v_fwd.O1.ll"
#guard run vbO1 == ("ret 0", "x")
#guard run vFwdO1 == ("ret 0", "ab")

/-! ## `errno` on the failure paths POSIX requires

A failing `malloc`, `calloc` or `realloc`, and an output error of `puts`, `putchar` or `printf`,
set `errno` (POSIX.1-2024): UB under a `memory(...)` of the call or of a calling function that
excludes writing it (`Libc.errnoSet`). A success writes no `errno` (a named assumption). -/

/-- Every internal answer `1`: every allocation fails (`Libc.allocSucceeds`). -/
def failOrc : Orc := { Orc.zero with int := fun _ => 1 }

/-- `malloc` declared with `attrs`, called from `main` (with `mainAttrs`): whether it failed. -/
def mallocFail (attrs : String) (mainAttrs : String := "") : String := s!"
declare ptr @malloc(i64) {attrs}
define i32 @main() {mainAttrs} \{
  %p = call ptr @malloc(i64 4)
  %n = icmp eq ptr %p, null
  %r = zext i1 %n to i32
  ret i32 %r
}"

-- LLVM 23's declaration lets `malloc` write `errno`; a declaration without `errnomem` does not.
#guard (run (mallocFail "memory(inaccessiblemem: readwrite, errnomem: write)") (o := failOrc)).1
  == "ret 1"
#guard (run (mallocFail "") (o := failOrc)).1 == "ret 1"
#guard (match halt (mallocFail "memory(inaccessiblemem: readwrite)") (o := failOrc) with
  | .ok (.done _ (.error (.ub why), _)) => (why.splitOn "sets errno on failure").length > 1
  | _ => false)
-- A success writes no `errno`: the same declaration, the zero oracle.
#guard (run (mallocFail "memory(inaccessiblemem: readwrite)")).1 == "ret 0"
-- A calling function's `memory(...)` judges it too.
#guard (match halt (mallocFail "" "memory(inaccessiblemem: readwrite)") (o := failOrc) with
  | .ok (.done _ (.error (.ub why), _)) => (why.splitOn "sets errno on failure").length > 1
  | _ => false)
#guard (run (mallocFail "" "memory(inaccessiblemem: readwrite, errnomem: readwrite)")
  (o := failOrc)).1 == "ret 1"

/-- `puts` declared with `attrs`: its result. -/
def putsDecl (attrs : String) : String := s!"
@s = private constant [3 x i8] c\"hi\\00\"
declare i32 @puts(ptr) {attrs}
define i32 @main() \{
  %r = call i32 @puts(ptr @s)
  ret i32 %r
}"

-- A write error (write answer `1`): `EOF`, and `errno` set, which `errnomem: write` allows.
#guard (run (putsDecl "memory(argmem: read, inaccessiblemem: readwrite, errnomem: write)")
  (o := envOrc [0, 1])).1 == "ret 4294967295"
#guard (match halt (putsDecl "memory(argmem: read, inaccessiblemem: readwrite)") (o := envOrc [0, 1]) with
  | .ok (.done _ (.error (.ub why), _)) => (why.splitOn "sets errno on failure").length > 1
  | _ => false)
-- No write error: no `errno`.
#guard (run (putsDecl "memory(argmem: read, inaccessiblemem: readwrite)")).1 == "ret 1"

/-! ## `%p` of a null pointer

Its form is implementation-defined (C17 7.21.6.1p8; glibc prints `(nil)`): `unsupported`,
after every check the call decides. -/

/-- `printf(fmt, args)` with the format `fmt` (escaped for an LLVM string of `n` bytes), declared with
`attrs`; `%q` and `%z` are pointers without provenance, at 4096 and 0. -/
def printfP (fmt : String) (n : Nat) (args : String) (attrs : String := "") : String := s!"
@f = private constant [{n} x i8] c\"{fmt}\"
declare i32 @printf(ptr, ...) {attrs}
define i32 @main() \{
  %q = inttoptr i64 4096 to ptr
  %z = inttoptr i64 0 to ptr
  %r = call i32 (ptr, ...) @printf(ptr @f, {args})
  ret i32 0
}"

-- Null, with or without provenance, prints glibc's `(nil)` (`printf-pointer-form`).
#guard run (printfP "%p\\0A\\00" 4 "ptr null") == ("ret 0", "(nil)\n")
#guard run (printfP "%p\\0A\\00" 4 "ptr %z") == ("ret 0", "(nil)\n")
#guard unsupHas (printfP "%p\\0A\\00" 4 "ptr @f") "with provenance"
-- A pointer without provenance prints glibc's form (`printf-pointer-form`, a named target fact).
#guard run (printfP "%p\\0A\\00" 4 "ptr %q") == ("ret 0", "0x1000\n")
-- Check order: `%p` with provenance, then a wrongly typed `%d`: the `%d`'s UB first.
#guard ubHas (printfP "%p %d\\0A\\00" 7 "ptr @f, ptr null") "does not have the type"
-- `noreturn`: printf returns whatever `%p` prints, so the call is UB once the environment lets it
-- go on (the zero oracle).
#guard ubHas (printfP "%p\\0A\\00" 4 "ptr @f" "noreturn") "noreturn"
-- A write error under a right that excludes `errno`: UB whatever `%p` prints.
#guard (match halt (printfP "%p\\0A\\00" 4 "ptr @f" "memory(argmem: read, inaccessiblemem: readwrite)")
    (o := envOrc [0, 1]) with
  | .ok (.done _ (.error (.ub why), _)) => (why.splitOn "sets errno on failure").length > 1
  | _ => false)

/-- A built-in `decl` (with `attrs`) whose call `call` fails at the oracle `o`: UB from `errno`. -/
def errnoUB (decl call : String) (o : Orc) : Bool :=
  match halt s!"
{decl} memory(argmem: readwrite, inaccessiblemem: readwrite)
define i32 @main() \{
  {call}
  ret i32 0
}" (o := o) with
  | .ok (.done _ (.error (.ub why), _)) => (why.splitOn "sets errno on failure").length > 1
  | _ => false

#guard errnoUB "declare ptr @calloc(i64, i64)" "%p = call ptr @calloc(i64 2, i64 4)" failOrc
#guard errnoUB "declare ptr @realloc(ptr, i64)" "%p = call ptr @realloc(ptr null, i64 4)" failOrc
#guard errnoUB "declare i32 @putchar(i32)" "%r = call i32 @putchar(i32 65)" (envOrc [0, 1])
-- A null result at size 0 sets no `errno` (POSIX: "may"; the semantics' fixed fact).
#guard (run (mallocFail "memory(inaccessiblemem: readwrite)" |>.replace "i64 4" "i64 0")
  (o := failOrc)).1 == "ret 1"
-- Check order: a later conversion's wrong argument type is UB, decided on the same step.
#guard ubHas (printfP "%p %d\\0A\\00" 7 "ptr null, ptr null") "does not have the type"

/-! ## The third round's cases -/

-- `%a` prints something: a write error under an excluding right is UB before its `unsupported`.
#guard (match halt (printfP "%a\\0A\\00" 4 "double 1.0" "memory(argmem: read, inaccessiblemem: readwrite)")
    (o := envOrc [0, 1]) with
  | .ok (.done _ (.error (.ub why), _)) => (why.splitOn "sets errno on failure").length > 1
  | _ => false)
-- A deferred conversion's own argument kind is checked first: UB.
#guard ubHas (printfP "%ls\\0A\\00" 5 "i32 1") "does not have the type"
#guard ubHas (printfP "%Lf\\0A\\00" 5 "i64 1") "does not have the type"
#guard ubHas (printfP "%ls\\0A\\00" 5 "ptr null") "%ls of a null pointer"

/-- `realloc` of `operator new`'s block, at `size`: the family check alone off the success path. -/
def reallocNew (size : Nat) : String := s!"
declare ptr @_Znwm(i64)
declare ptr @realloc(ptr, i64)
define i32 @main() \{
  %p = call ptr @_Znwm(i64 8)
  %q = call ptr @realloc(ptr %p, i64 {size})
  ret i32 0
}"

#guard unsupHas (reallocNew 0) "another allocation family"
#guard unsupHas (reallocNew 8) "another allocation family"
-- (Size 0 is off the success path: the family check alone, as on a failure.)

/-- `realloc` of a `malloc`'d block holding `7`, at the internal answers `o`: the failure path
returns null and leaves the old block alone (C17 7.22.3.5p4), whose `7` is read back. -/
def reallocKeep : String := "
declare ptr @malloc(i64)
declare ptr @realloc(ptr, i64)
define i32 @main() {
  %p = call ptr @malloc(i64 4)
  store i32 7, ptr %p
  %q = call ptr @realloc(ptr %p, i64 8)
  %n = icmp eq ptr %q, null
  br i1 %n, label %fail, label %ok
fail:
  %v = load i32, ptr %p
  ret i32 %v
ok:
  ret i32 0
}"

/-- `1` at `realloc`'s success choice, the ninth internal answer (the driver's setup and
`malloc`'s success and address draw the earlier ones; at the seventh, `malloc` fails): it fails
(`Libc.allocSucceeds`). -/
def reallocFailOrc : Orc := { Orc.zero with int := fun i => if i = 8 then 1 else 0 }

#guard (run reallocKeep).1 == "ret 0"
#guard (run reallocKeep (o := reallocFailOrc)).1 == "ret 7"

/-! ## The call's `unsupported` answers after its decided UB (`Libc.pending`)

A read a built-in makes that the call's own right `write` excludes (under which LangRef makes the
read poison) is `unsupported`, raised after the UB the call decides: its own accesses, `errno`, the
result's checks (`noreturn`), and before a trap; a write such a right excludes stays UB
(`prelude`), and so does a read under the call's own right `none` (LLVM's reading, docs: readings of LangRef, "Reads under a memory(...) right none"). So is a read of inaccessible memory that a live activation's
right `write` excludes (`kindReadExcluded?`). A built-in that may synchronise (the allocator, the
streams), called under `nosync` in a module that may run another thread, is `unsupported` too. -/

/-- `strlen("hi")` declared with `attrs`, of `arg`. -/
def strlenMem (attrs : String) (arg : String := "ptr @s") : String := s!"
@s = private constant [3 x i8] c\"hi\\00\"
declare ptr @malloc(i64)
declare void @free(ptr)
declare i64 @strlen(ptr) {attrs}
define i32 @main() \{
  %p = call ptr @malloc(i64 4)
  call void @free(ptr %p)
  %n = call i64 @strlen({arg})
  %r = trunc i64 %n to i32
  ret i32 %r
}"

#guard (run (strlenMem "")).1 == "ret 2"
-- The read of its string under `argmem: write`: `unsupported`; under `argmem: none`, UB (LLVM
-- reads such a call as reading nothing: EarlyCSE merges two of them across a store).
#guard unsupHas (strlenMem "memory(argmem: write)") "reads argument memory"
#guard ubHas (strlenMem "memory(argmem: none, inaccessiblemem: readwrite)")
  "excludes what the library function accesses"
-- The call's decided UB first: a freed string, a `noreturn` built-in that returns.
#guard (ubMsg (strlenMem "memory(argmem: write)" "ptr %p")).isSome
#guard ubHas (strlenMem "noreturn memory(argmem: write)") "noreturn"
-- A write the right excludes stays UB: `memset` under `argmem: read`.
#guard ubHas "
@g = global [4 x i8] zeroinitializer
declare ptr @memset(ptr, i32, i64) memory(argmem: read)
define i32 @main() {
  %p = call ptr @memset(ptr @g, i32 0, i64 4)
  ret i32 0
}" "excludes what the library function accesses"

-- `malloc` under `inaccessiblemem: write` reads the allocator's state: `unsupported` when it
-- succeeds; when it fails, its `errno` write, which the declaration's `errnomem: none` excludes,
-- is UB first. Under `inaccessiblemem: read` its write is UB.
#guard unsupHas (mallocFail "memory(inaccessiblemem: write)") "reads inaccessible memory"
#guard (match halt (mallocFail "memory(inaccessiblemem: write)") (o := failOrc) with
  | .ok (.done _ (.error (.ub why), _)) => (why.splitOn "sets errno on failure").length > 1
  | _ => false)
#guard ubHas (mallocFail "memory(inaccessiblemem: read)") "excludes what the library function"

/-- `abort` declared with `attrs`. -/
def abortMem (attrs : String) : String := s!"
declare void @abort() {attrs}
define i32 @main() \{
  call void @abort()
  unreachable
}"

-- `abort` reads and writes the process's state (`Fn.effects`): under `inaccessiblemem: write` its
-- read is `unsupported`, raised before the trap.
#guard (run (abortMem "noreturn nounwind")).1 == "trap"
#guard unsupHas (abortMem "noreturn nounwind memory(inaccessiblemem: write)")
  "reads inaccessible memory"
#guard (ubMsg (abortMem "noreturn nounwind memory(inaccessiblemem: read)")).isSome

-- A live activation's `inaccessiblemem: write` (here `main`'s) bars the allocator's read of its
-- state as the call's own right does: `unsupported` (`kindReadExcluded?`), as the thread
-- library's `stateReadBarred`; when `malloc` fails, its `errno` write, which the activation's
-- `errnomem: read` excludes, is UB first. Under `inaccessiblemem: read` the allocation's write is
-- UB (`kindExcluded?`); with no right barred the call runs.
#guard (run (mallocFail "" "memory(readwrite)")).1 == "ret 0"
#guard unsupHas (mallocFail "" "memory(readwrite, inaccessiblemem: write)")
  "reads inaccessible memory, which a calling function may write but not read"
#guard (match halt (mallocFail "" "memory(readwrite, inaccessiblemem: write, errnomem: read)")
    (o := failOrc) with
  | .ok (.done _ (.error (.ub why), _)) => (why.splitOn "sets errno on failure").length > 1
  | _ => false)
#guard unsupHas (mallocFail "" "memory(readwrite, inaccessiblemem: write, errnomem: read)")
  "may write but not read"
#guard ubHas (mallocFail "" "memory(readwrite, inaccessiblemem: read)")
  "accesses inaccessible memory, which the calling function may not"

/-- `f`, whose `memory(...)` is `attrs`, calls `g`, which runs `body`: the activation two frames up. -/
def actOuter (attrs body : String) : String := s!"
@s = private constant [3 x i8] c\"hi\\00\"
declare ptr @malloc(i64)
declare void @free(ptr)
declare i64 @strlen(ptr)
declare void @abort()
define i32 @g() \{
{body}
}
define i32 @f() {attrs} \{
  %r = call i32 @g()
  ret i32 %r
}
define i32 @main() \{
  %r = call i32 @f()
  ret i32 %r
}"

/-- `g` allocates a block and frees it. -/
def gMalloc : String := "  %p = call ptr @malloc(i64 4)\n  call void @free(ptr %p)\n  ret i32 0"
/-- `g` frees a stack object: UB in the call's own step. -/
def gFree : String := "  %a = alloca i32\n  call void @free(ptr %a)\n  ret i32 0"
/-- `g` measures a string: `strlen` reads no inaccessible memory. -/
def gStrlen : String := "  %n = call i64 @strlen(ptr @s)\n  %r = trunc i64 %n to i32\n  ret i32 %r"
/-- `g` aborts: `abort` reads the process's state, raised before the trap. -/
def gAbort : String := "  call void @abort()\n  unreachable"

#guard (run (actOuter "" gMalloc)).1 == "ret 0"
#guard unsupHas (actOuter "memory(readwrite, inaccessiblemem: write)" gMalloc)
  "@malloc reads inaccessible memory"
#guard (ubMsg (actOuter "" gFree)).isSome
#guard (ubMsg (actOuter "memory(readwrite, inaccessiblemem: write)" gFree)).isSome
#guard (run (actOuter "memory(readwrite, inaccessiblemem: write)" gStrlen)).1 == "ret 2"
#guard (run (actOuter "" gAbort)).1 == "trap"
#guard unsupHas (actOuter "memory(readwrite, inaccessiblemem: write)" gAbort)
  "@abort reads inaccessible memory"

/-- A `nosync` function `f` freeing `%p` (`body`), in a module that declares `ext` (an external
function run as an environment frame, which may start a thread of its own). -/
def nosyncFree (ext : String) (body : String := "  call void @free(ptr %p)") : String := s!"
declare ptr @malloc(i64)
declare void @free(ptr)
{ext}
define void @f(ptr %p) nosync \{
{body}
  ret void
}
define i32 @main() \{
  %p = call ptr @malloc(i64 4)
  call void @f(ptr %p)
  ret i32 0
}"

-- One thread (no environment frame, no `pthread_create`): defined.
#guard (run (nosyncFree "")).1 == "ret 0"
-- Another thread may run: the allocator's synchronisation under `nosync` is `unsupported`.
#guard unsupHas (nosyncFree "declare void @ext()") "called under nosync"
#guard unsupHas (nosyncFree "declare i32 @pthread_create(ptr, ptr, ptr, ptr)")
  "called under nosync"
-- A double free is UB first (`Mem.free`, in the call's own step).
#guard (ubMsg ((nosyncFree "declare void @ext()").replace
  "  call void @f(ptr %p)" "  call void @free(ptr %p)\n  call void @f(ptr %p)")).isSome
-- The call site's own `nosync`: the same.
#guard unsupHas ((nosyncFree "declare void @ext()").replace "call ptr @malloc(i64 4)"
  "call ptr @malloc(i64 4) nosync") "called under nosync"

/-! ## `printf`'s `%n` after a conversion the semantics does not run

The count it stores is no standard's: `format` decides what does not depend on it (the format,
every argument's kind, each `%n`'s target, the reads before) and reads nothing after it; the step
refuses before the accesses' checks. -/

/-- `printf(fmt, args)` (`n` bytes of `fmt`), with `@b1` a one-byte array, `@b4` a four-byte one
holding no NUL, aligned for `%n`'s `int`, and `%p` a freed block. -/
def printfN (fmt : String) (n : Nat) (args : String) : String := s!"
@f = private constant [{n} x i8] c\"{fmt}\"
@b1 = global [1 x i8] c\"x\"
@b4 = global [4 x i8] c\"abcd\", align 4
declare ptr @malloc(i64)
declare void @free(ptr)
declare i32 @printf(ptr, ...)
define i32 @main() \{
  %p = call ptr @malloc(i64 4)
  call void @free(ptr %p)
  %r = call i32 (ptr, ...) @printf(ptr @f, {args})
  ret i32 0
}"

-- The `%s` after the `%n` is not read: glibc's `%a` makes the count 256, which `%hhn` stores as
-- 0; the semantics' 250 would read past `@b1` (UB). Now `unsupported`.
#guard unsupHas (printfN "%a%250d%hhn%s\\00" 14 "double 1.0, i32 0, ptr @b1, ptr @b1") "%a"
#guard unsupHas (printfN "%a%n%s\\00" 7 "double 1.0, ptr @b4, ptr @b4") "%a"
-- What does not depend on the count is UB first: a freed target, a later argument's kind.
#guard (ubMsg (printfN "%a%n\\00" 5 "double 1.0, ptr %p")).isSome
#guard ubHas (printfN "%a%n%d\\00" 7 "double 1.0, ptr @b4, ptr @b4") "does not have the type"
-- Without a deferred conversion before it, `%n` and a later `%s` run.
#guard run (printfN "%n%s\\00" 5 "ptr @b4, ptr @b4") == ("ret 0", "")

/-! ### Reads under a right `none`

LangRef gives a read under `memory(...)`'s `none` no consequence ("No reads or writes to the
location are observed outside the function", `LangRef c46feed:2341-2342`): a built-in's read of
memory its caller's `memory(...)` gives the right `none` is `unsupported`, raised once the call's
decided UB is judged (`printf`'s format and `%s`, `__assert_fail`'s strings, `realloc`'s copy). -/

/-- `@f`, under `memory({rights})`, calls `{call}` on the writable global strings `@fmt` and `@s`. -/
def noneReadSrc (rights call : String) (decls : String := "") : String := s!"
@fmt = global [5 x i8] c\"%s%d\\00\"
@s = global [3 x i8] c\"hi\\00\"
@file = global [4 x i8] c\"t.c\\00\"
declare i32 @printf(ptr, ...)
declare void @__assert_fail(ptr, ptr, i32, ptr)
declare ptr @malloc(i64)
declare ptr @realloc(ptr, i64)
{decls}
define i32 @f(ptr %h) memory({rights}) \{
{call}
  ret i32 0
}
define i32 @main() \{
  %h = call ptr @malloc(i64 4)
  %r = call i32 @f(ptr %h)
  ret i32 %r
}"

/-- `rights` with every right but `other` and `argmem`: `@fmt`, `@s` and the heap block are other
memory, read under `none`. -/
def kindsOnly : String := "inaccessiblemem: readwrite, errnomem: readwrite"

#guard ubHas (noneReadSrc kindsOnly "  %c = call i32 (ptr, ...) @printf(ptr @s)") "right none"
#guard ubHas (noneReadSrc kindsOnly "  %c = call i32 (ptr, ...) @printf(ptr @fmt, ptr @s, i32 1)")
  "right none"
-- With a default right `read`, the same calls run.
#guard (run (noneReadSrc ("read, " ++ kindsOnly) "  %c = call i32 (ptr, ...) @printf(ptr @fmt, ptr @s, i32 1)")) ==
  ("ret 0", "hi1")
-- The call's decided UB first: a missing argument (C17 7.21.6.1p2), and a `noreturn` declaration.
#guard (run (noneReadSrc kindsOnly "  %c = call i32 (ptr, ...) @printf(ptr @fmt, ptr @s)")).1 == "ub"
#guard ubHas ((noneReadSrc kindsOnly "  %c = call i32 (ptr, ...) @printf(ptr @s)").replace
  "declare i32 @printf(ptr, ...)" "declare i32 @printf(ptr, ...) noreturn") "noreturn"
-- `__assert_fail`'s strings: UB before the abort (LLVM's reading of `none`, docs: readings of
-- LangRef, "Reads under a memory(...) right none").
#guard ubHas (noneReadSrc kindsOnly "  call void @__assert_fail(ptr @s, ptr @file, i32 3, ptr null)")
  "right none"
#guard (run (noneReadSrc ("read, " ++ kindsOnly) "  call void @__assert_fail(ptr @s, ptr @file, i32 3, ptr null)")).1 == "trap"
-- `realloc`'s copy of the old block (argument memory, under `argmem: none`); the control lets it
-- read.
#guard ubHas (noneReadSrc kindsOnly "  %q = call ptr @realloc(ptr %h, i64 8)") "right none"
#guard run (noneReadSrc (kindsOnly ++ ", argmem: readwrite") "  %q = call ptr @realloc(ptr %h, i64 8)") ==
  ("ret 0", "")

/-! ## The string readers' names, prototypes and attribute rows

Their runs are in `Tests/IR/Sem/StrRead.lean`. -/

-- Each name is the reader at its C prototype, and only there.
#guard ["memcmp", "bcmp", "strcmp", "strcoll", "strncmp", "strcasecmp", "strncasecmp", "memchr",
  "memrchr", "rawmemchr", "strchr", "strrchr", "strchrnul", "strstr", "strpbrk", "strspn",
  "strcspn", "strnlen"].all fun n => (Libc.Fn.ofName? n).any (· matches .strRead _)
#guard (Decl.builtin? { name := "memcmp", ty := ⟨[.ptr, .ptr, .int 64], .int 32, false⟩ }) ==
  some (.strRead .memcmp)
#guard (Decl.builtin? { name := "memcmp", ty := ⟨[.ptr, .ptr, .int 32], .int 32, false⟩ }) == none
#guard (Decl.builtin? { name := "strchr", ty := ⟨[.ptr, .int 32], .ptr, false⟩ }) ==
  some (.strRead .strchr)
-- They read their pointer arguments and nothing else; the searches return their first one.
#guard Libc.Fn.effects (.strRead .strstr) == Libc.Fn.effects .strlen
#guard (Libc.Fn.argEffect (.strRead .strchr) 0).returned
#guard !(Libc.Fn.argEffect (.strRead .strchr) 1).reads
#guard (Libc.Fn.argEffect (.strRead .strstr) 1).reads && !(Libc.Fn.argEffect (.strRead .strstr) 1).returned
#guard !(Libc.Fn.argEffect (.strRead .memcmp) 0).returned
#guard !(Libc.Fn.endsRun (.strRead .strcmp)) && !(Libc.Fn.maySync (.strRead .strcmp))

end LLVM2Lean.Tests.IR.Sem.Libc
