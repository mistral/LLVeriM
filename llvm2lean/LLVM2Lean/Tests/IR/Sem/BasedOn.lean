import LLVM2Lean.Frontend.Elab
import LLVM2Lean.IR.Syntax.Wf
import LLVM2Lean.IR.Sem.Run
import LLVM2Lean.IR.Spec.Call

/-!
# End to end: "based on" provenance (docs: pointers, "Roots: what a pointer is based on")

Each check, with a defined and an undefined program, elaborated with the default options, checked
by `Module.wf` and run at the zero oracle:

* `initializes` (LangRef: a load through the argument of a byte not stored through it is poison,
  unmarked bytes are `undef` at the return), including the alias store that entry poisoning got
  wrong;
* `inrange` (accesses outside the window are UB, through memory too; `ptrtoint` and comparisons
  out of the closed window are poison);
* `memory(argmem: …)` that tells argument memory apart, on a definition and at a call site;
* parameter `readonly`/`writeonly`/`readnone`, `captures(none)`, `nofree`;
* the exact `noalias` check, on by default (`SemCfg.noaliasExact`; off at `SemCfg.relaxed`).

Then two Clang `-O1` programs whose functions carry inferred `readonly`/`writeonly`/
`captures(none)`/`initializes`/`memory(argmem: …)` (`basedon_c/`), with the output of the native
build; the conservative extension on a root-free program; and trust's zero-size `byval`
reproducer.
-/

namespace LLVM2Lean.Tests.IR.Sem.BasedOn

open LLVM2Lean FVM LLVM2Lean.IR LLVM2Lean.Frontend

/-- Parse, elaborate, check and run function `fname` of `src` under `cfg` at the oracle `o` (the
zero oracle by default): the outcome, the standard output and the final state. -/
def runCfg (cfg : SemCfg) (src fname : String) (o : Orc := Orc.zero) :
    Except String (Except Outcome Ret × String × St) := do
  let m ← elaborateText src
  m.wf
  let some f := m.funcs.findIdx? (·.name == fname) | throw s!"no function {fname}"
  match runAt cfg m f [] o with
  | .ret evs (r, s) =>
    let out := evs.foldl (fun acc e => match e with
      | .out 1 bs => acc ++ String.ofList (bs.map (Char.ofNat ·.toNat))
      | _ => acc) ""
    return (r, out, s)
  | .div _ => throw "diverges"

/-- The `i32` result of a run under `cfg` (at the oracle `o`), or how it ended. -/
def resultCfg (cfg : SemCfg) (src fname : String) (o : Orc := Orc.zero) : String :=
  match runCfg cfg src fname o with
  | .ok (.ok (.ret (.int 32 (.val x))), _, _) => toString x.toInt
  | .ok (.ok (.ret .unit), _, _) => "void"
  | .ok (.ok _, _, _) => "other value"
  | .ok (.error (.ub _), _, _) => "ub"
  | .ok (.error (.unsupported _), _, _) => "unsupported"
  | .ok (.error e, _, _) => s!"outcome {repr e}"
  | .error e => s!"error: {e}"

def result (src fname : String) : String := resultCfg {} src fname

/-- The standard output of a run that returned. -/
def stdout (src fname : String) : Option String :=
  match runCfg {} src fname with
  | .ok (.ok _, out, _) => some out
  | _ => none

/-- Whether some pointer of the run carried a root (`St.tagged`), for a run that returned. -/
def tagged (src fname : String) : Option Bool :=
  match runCfg {} src fname with
  | .ok (.ok _, _, s) => some s.tagged
  | _ => none

/-! ## `initializes` -/

def initializes : String := "
define i32 @use(i32 noundef %x) {
  ret i32 %x
}
define i32 @aliasStore(ptr initializes((0, 4)) %p, ptr %q) {
  store i32 5, ptr %q
  %v = load i32, ptr %p
  store i32 1, ptr %p
  ret i32 %v
}
define void @aliasOnly(ptr initializes((0, 4)) %p, ptr %q) {
  store i32 5, ptr %q
  ret void
}
define i32 @writeThenAlias(ptr initializes((0, 4)) %p, ptr %q) {
  store i32 3, ptr %p
  %v = load i32, ptr %q
  ret i32 %v
}
define void @memsetInit(ptr initializes((0, 4)) %p) {
  call void @llvm.memset.p0.i64(ptr %p, i8 1, i64 4, i1 false)
  ret void
}
define i32 @ub1() {
  %a = alloca i32
  %v = call i32 @aliasStore(ptr %a, ptr %a)
  %r = call i32 @use(i32 %v)
  ret i32 %r
}
define i32 @ub2() {
  %a = alloca i32
  call void @aliasOnly(ptr %a, ptr %a)
  %v = load i32, ptr %a
  %r = call i32 @use(i32 %v)
  ret i32 %r
}
define i32 @ok1() {
  %a = alloca i32
  %v = call i32 @writeThenAlias(ptr %a, ptr %a)
  %r = call i32 @use(i32 %v)
  ret i32 %r
}
define i32 @ok2() {
  %a = alloca i32
  call void @memsetInit(ptr %a)
  %v = load i32, ptr %a
  %r = call i32 @use(i32 %v)
  ret i32 %r
}
declare void @llvm.memset.p0.i64(ptr, i8, i64, i1)"

-- A byte written through another pointer is not marked: read through the argument it is poison
-- (entry poisoning made it the alias's value), and it is `undef` again after the return.
#guard result initializes "ub1" == "ub"
#guard result initializes "ub2" == "ub"
-- Stores through the argument, or a `memset` through it, mark the bytes.
#guard result initializes "ok1" == "3"
#guard result initializes "ok2" == "16843009"

/-! ## `inrange` -/

def inrange : String := "
@vt = constant [4 x i64] [i64 10, i64 20, i64 30, i64 40]
@slot = global ptr null
define i32 @use(i32 noundef %x) {
  ret i32 %x
}
define i32 @inWin() {
  %v = load i64, ptr getelementptr inbounds inrange(-8, 8) (i8, ptr @vt, i64 16)
  %q = getelementptr i8, ptr getelementptr inbounds inrange(-8, 8) (i8, ptr @vt, i64 16), i64 -8
  %w = load i64, ptr %q
  %s = add i64 %v, %w
  %r = trunc i64 %s to i32
  ret i32 %r
}
define i32 @outWin() {
  %q = getelementptr i8, ptr getelementptr inbounds inrange(-8, 8) (i8, ptr @vt, i64 16), i64 8
  %w = load i64, ptr %q
  %r = trunc i64 %w to i32
  ret i32 %r
}
define i32 @throughMemory() {
  store ptr getelementptr inbounds inrange(-8, 8) (i8, ptr @vt, i64 16), ptr @slot
  %p = load ptr, ptr @slot
  %q = getelementptr i8, ptr %p, i64 -16
  %w = load i64, ptr %q
  %r = trunc i64 %w to i32
  ret i32 %r
}
define i32 @cmpIn() {
  %c = icmp eq ptr getelementptr inbounds inrange(-8, 8) (i8, ptr @vt, i64 16), getelementptr (i8, ptr @vt, i64 24)
  %z = zext i1 %c to i32
  %r = call i32 @use(i32 %z)
  ret i32 %r
}
define i32 @cmpNull() {
  %c = icmp eq ptr getelementptr inbounds inrange(-8, 8) (i8, ptr @vt, i64 16), null
  %z = zext i1 %c to i32
  %r = call i32 @use(i32 %z)
  ret i32 %r
}
define i32 @toInt() {
  %i = ptrtoint ptr getelementptr inbounds inrange(-8, 8) (i8, ptr @vt, i64 16) to i64
  %t = trunc i64 %i to i32
  %r = call i32 @use(i32 %t)
  ret i32 %r
}"

-- In the window `[8, 24)` of `@vt`: `30 + 20`.
#guard result inrange "inWin" == "50"
-- Outside it, directly or after a round trip through memory: UB.
#guard result inrange "outWin" == "ub"
#guard result inrange "throughMemory" == "ub"
-- Comparisons: defined in the closed window `[8, 24]` (one past the end included), poison with
-- null; `ptrtoint` is poison.
#guard result inrange "cmpIn" == "0"
#guard result inrange "cmpNull" == "ub"
#guard result inrange "toInt" == "ub"

/-! ## `memory(argmem: …)` -/

def argmem : String := "
@g = global i32 1
define i32 @rd(ptr %p) memory(argmem: read) {
  %v = load i32, ptr %p
  ret i32 %v
}
define void @wr(ptr %p) memory(argmem: read) {
  store i32 1, ptr %p
  ret void
}
define i32 @glob(ptr %p) memory(argmem: read) {
  %v = load i32, ptr @g
  ret i32 %v
}
define i32 @own() memory(argmem: read) {
  %a = alloca i32
  store i32 4, ptr %a
  %v = load i32, ptr %a
  ret i32 %v
}
define void @callee(ptr %p) {
  store i32 9, ptr %p
  ret void
}
define void @viaCallee(ptr %p) memory(argmem: readwrite) {
  call void @callee(ptr %p)
  ret void
}
define void @globViaCallee(ptr %p) memory(argmem: readwrite) {
  call void @callee(ptr @g)
  ret void
}
define i32 @okRd() {
  %a = alloca i32
  store i32 6, ptr %a
  %v = call i32 @rd(ptr %a)
  ret i32 %v
}
define i32 @ubWr() {
  %a = alloca i32
  call void @wr(ptr %a)
  ret i32 0
}
define i32 @ubGlob() {
  %a = alloca i32
  %v = call i32 @glob(ptr %a)
  ret i32 %v
}
define i32 @okOwn() {
  %v = call i32 @own()
  ret i32 %v
}
define i32 @okCallee() {
  %a = alloca i32
  call void @viaCallee(ptr %a)
  %v = load i32, ptr %a
  ret i32 %v
}
define i32 @ubCallee() {
  %a = alloca i32
  call void @globViaCallee(ptr %a)
  ret i32 0
}
define i32 @ubSite() {
  %a = alloca i32
  call void @callee(ptr %a) memory(argmem: read)
  ret i32 0
}
define i32 @okSite() {
  %a = alloca i32
  call void @callee(ptr %a) memory(argmem: write)
  %v = load i32, ptr %a
  ret i32 %v
}"

#guard result argmem "okRd" == "6"
#guard result argmem "ubWr" == "ub"
-- A global is not argument memory: `other` is `none`, a read under which LangRef gives no
-- consequence, but LLVM 23.1.6 reads the function as reading nothing: UB (`StG.noneRead`, docs:
-- readings of LangRef, "Reads under a memory(...) right none").
#guard result argmem "ubGlob" == "ub"
#guard match runCfg {} argmem "ubGlob" with
  | .ok (.error (.ub w), _, _) => (w.splitOn "gives the right none").length > 1
  | _ => false
-- The activation's own `alloca`s are exempt.
#guard result argmem "okOwn" == "4"
-- A callee's access through a pointer based on the argument is argument memory; one through a
-- global is not.
#guard result argmem "okCallee" == "9"
#guard result argmem "ubCallee" == "ub"
-- On a call site, met with the definition's.
#guard result argmem "ubSite" == "ub"
#guard result argmem "okSite" == "9"

/-! ## `readonly`, `writeonly`, `readnone` -/

def roWoRn : String := "
define void @ro(ptr readonly %p) {
  store i32 1, ptr %p
  ret void
}
define void @roAlias(ptr readonly %p, ptr %q) {
  store i32 2, ptr %q
  ret void
}
define i32 @wo(ptr writeonly %p) {
  %v = load i32, ptr %p
  ret i32 %v
}
define void @woOk(ptr writeonly %p) {
  store i32 3, ptr %p
  ret void
}
define i32 @rn(ptr readnone %p) {
  %v = load i32, ptr %p
  ret i32 %v
}
define i32 @rnOk(ptr readnone %p) {
  %c = icmp eq ptr %p, null
  %z = zext i1 %c to i32
  ret i32 %z
}
define i32 @ubRo() {
  %a = alloca i32
  call void @ro(ptr %a)
  ret i32 0
}
define i32 @okRo() {
  %a = alloca i32
  call void @roAlias(ptr %a, ptr %a)
  %v = load i32, ptr %a
  ret i32 %v
}
define i32 @ubWo() {
  %a = alloca i32
  store i32 0, ptr %a
  %v = call i32 @wo(ptr %a)
  ret i32 %v
}
define i32 @okWo() {
  %a = alloca i32
  call void @woOk(ptr %a)
  %v = load i32, ptr %a
  ret i32 %v
}
define i32 @ubRn() {
  %a = alloca i32
  store i32 0, ptr %a
  %v = call i32 @rn(ptr %a)
  ret i32 %v
}
define i32 @okRn() {
  %a = alloca i32
  %v = call i32 @rnOk(ptr %a)
  ret i32 %v
}"

#guard result roWoRn "ubRo" == "ub"
-- Writing the same memory through another pointer is allowed ("through this pointer argument").
#guard result roWoRn "okRo" == "2"
-- A load through a `writeonly` parameter before any write reads poison (LangRef: "understood in
-- the same way as the `memory(write)` attribute"), not UB: the function returns poison.
#guard result roWoRn "ubWo" == "other value"
#guard result roWoRn "okWo" == "3"
#guard result roWoRn "ubRn" == "ub"
#guard result roWoRn "okRn" == "0"

/-! ## `captures(none)` and `nofree` -/

def capFree : String := "
@keep = global ptr null
declare ptr @malloc(i64)
declare void @free(ptr)
define void @esc(ptr captures(none) %p) {
  store ptr %p, ptr @keep
  ret void
}
define i32 @escUse(ptr captures(none) %p) {
  store ptr %p, ptr @keep
  %k = load ptr, ptr @keep
  %v = load i32, ptr %k
  ret i32 %v
}
define void @escRp(ptr captures(read_provenance) %p) {
  store ptr %p, ptr @keep
  ret void
}
define void @nf(ptr nofree %p) {
  call void @free(ptr %p)
  ret void
}
define void @nfOk(ptr nofree %p) {
  store i32 8, ptr %p
  ret void
}
define i32 @ubAfter() {
  %a = alloca i32
  store i32 5, ptr %a
  call void @esc(ptr %a)
  %k = load ptr, ptr @keep
  %v = load i32, ptr %k
  ret i32 %v
}
define i32 @okDuring() {
  %a = alloca i32
  store i32 5, ptr %a
  %v = call i32 @escUse(ptr %a)
  ret i32 %v
}
define i32 @okOwnPointer() {
  %a = alloca i32
  store i32 5, ptr %a
  call void @esc(ptr %a)
  %v = load i32, ptr %a
  ret i32 %v
}
define i32 @okReadAfter() {
  %a = alloca i32
  store i32 5, ptr %a
  call void @escRp(ptr %a)
  %k = load ptr, ptr @keep
  %v = load i32, ptr %k
  ret i32 %v
}
define i32 @ubWriteAfter() {
  %a = alloca i32
  call void @escRp(ptr %a)
  %k = load ptr, ptr @keep
  store i32 1, ptr %k
  ret i32 0
}
define i32 @ubFree() {
  %m = call ptr @malloc(i64 4)
  call void @nf(ptr %m)
  ret i32 0
}
define i32 @okFree() {
  %m = call ptr @malloc(i64 4)
  call void @nfOk(ptr %m)
  %v = load i32, ptr %m
  call void @free(ptr %m)
  ret i32 %v
}"

-- An access after the return through a copy the callee kept is UB; during the call, or through
-- the caller's own pointer, it is not.
#guard result capFree "ubAfter" == "ub"
#guard result capFree "okDuring" == "5"
#guard result capFree "okOwnPointer" == "5"
-- `captures(read_provenance)`: reads after the return are allowed, stores are not.
#guard result capFree "okReadAfter" == "5"
#guard result capFree "ubWriteAfter" == "ub"
-- `nofree`: freeing the argument during the call is UB; the caller may free it afterwards.
#guard result capFree "ubFree" == "ub"
#guard result capFree "okFree" == "8"

/-! ## `noalias`: the exact check, behind `SemCfg.noaliasExact` -/

def noalias : String := "
define i32 @na(ptr noalias %p, ptr %q) {
  store i32 1, ptr %p
  %v = load i32, ptr %q
  ret i32 %v
}
define i32 @aliased() {
  %a = alloca i32
  store i32 0, ptr %a
  %v = call i32 @na(ptr %a, ptr %a)
  ret i32 %v
}
define i32 @disjoint() {
  %a = alloca i32
  %b = alloca i32
  store i32 7, ptr %b
  %v = call i32 @na(ptr %a, ptr %b)
  ret i32 %v
}"

-- Off (`SemCfg.relaxed`): a caller assumption (docs: attributes and operand bundles, "noalias as a
-- caller assumption"), so no check.
#guard resultCfg SemCfg.relaxed noalias "aliased" == "1"
-- On (the default): a byte modified through the argument and read through another pointer is UB.
#guard resultCfg { noaliasExact := true } noalias "aliased" == "ub"
#guard resultCfg { noaliasExact := true } noalias "disjoint" == "7"

/-! ## Clang `-O1`: inferred attributes, matching the native build

`basedon_c/ro.c` and `basedon_c/str.c`, compiled with `clang -O1 --target=x86_64-unknown-linux-gnu
-S -emit-llvm` (Homebrew Clang 23.1.3): `nofree readonly captures(none)` and `memory(argmem:
read)`, `writeonly captures(none)` with `memory(argmem: write)`, `initializes((0, 8))`/`((0, 16))`,
`noalias … captures(none)`, `captures(address_is_null)`, `memory(argmem: readwrite)` around
`llvm.memcpy`/`memset`. Each line is the native build's output (macOS arm64, `clang -O1`). -/

def roO1 : String := include_str "basedon_c/ro.O1.ll"
def strO1 : String := include_str "basedon_c/str.O1.ll"

#guard stdout roO1 "main" == some "84 1260 16\n"
#guard stdout strO1 "main" == some "3 6 5 0 25 abcdefa 7\n"
#guard tagged roO1 "main" == some true

/-! ## Conservative extension

On a program without the constructs, roots change nothing. At each call
entry `bindRoots` takes no step when no argument needs a root (`bindRoots_of_none`), so no
pointer ever carries a root, every access takes the root-free fast path (`StG.accessFree`) and the
run is the one without roots. Here: a program with pointer arguments, memory, `select` and
calls, whose run never sets `St.tagged`. -/

def rootFree : String := "
define void @put(ptr noundef nonnull %p, i32 %v) {
  store i32 %v, ptr %p
  ret void
}
define i32 @pick(ptr %a, ptr %b, i1 %c) {
  %p = select i1 %c, ptr %a, ptr %b
  %v = load i32, ptr %p
  ret i32 %v
}
define i32 @main() {
  %a = alloca i32
  %b = alloca i32
  call void @put(ptr %a, i32 4)
  call void @put(ptr %b, i32 5)
  %x = call i32 @pick(ptr %a, ptr %b, i1 true)
  %y = call i32 @pick(ptr %a, ptr %b, i1 false)
  %r = add i32 %x, %y
  ret i32 %r
}"

#guard result rootFree "main" == "9"
#guard tagged rootFree "main" == some false

/-- The conservative extension at a call entry, for any root-free arguments: integer arguments
need no root whatever the attributes and `memory(...)`. -/
example (cfg : SemCfg) (eff : MemEffects) (ps : List ParamAttrs) (xs : List (BitVec 32)) :
    bindRoots cfg eff ps (xs.map fun x => .int 32 (.val x)) =
      pure (xs.map fun x => .int 32 (.val x)) :=
  bindRoots_of_none fun x hx => by
    obtain ⟨y, -, hy⟩ := List.mem_map.mp (List.of_mem_zip hx).1
    simp [needsRoot, ← hy]

/-! ## A zero-size `byval` (trust's reproducer)

`checkDeref` made the `byval` copy only for a nonzero size, so a `byval({})` argument reached the
callee uncopied and the call then freed the caller's own `alloca`. -/

def byvalZero : String := "
define void @f(ptr byval({}) align 1 %p) {
  ret void
}
define i32 @main() {
  %a = alloca i32
  store i32 7, ptr %a
  call void @f(ptr byval({}) align 1 %a)
  %v = load i32, ptr %a
  ret i32 %v
}"

#guard result byvalZero "main" == "7"

/-! ## Roots meet built-ins, the environment and edge cases: the programs of `calls/`

Small programs on roots at built-ins, at environment sites and at edge cases, kept in `calls/`, with
their verdicts. -/

/-- The oracle whose environment answers are `l`, then `0`. -/
def envOrc (l : List Nat) : Orc := { Orc.zero with env := fun i => l.getD i 0 }

/-- The environment answer that writes the data byte `v`. -/
def wr (v : Nat) : Nat := 2 * v + 1

/-! ### C strings read by built-ins are the caller's accesses (`Libc.cStr`) -/

def t1 : String := include_str "calls/t1.ll"
def t2 : String := include_str "calls/t2.ll"
def t3c : String := include_str "calls/t3c.ll"
def t11 : String := include_str "calls/t11.ll"
def p1Puts : String := include_str "calls/p1_puts.ll"
def p1Ps : String := include_str "calls/p1_ps.ll"
def p1Pn : String := include_str "calls/p1_pn.ll"
-- `strlen` through a `writeonly` parameter.
#guard result t1 "main" == "ub"
-- `strlen` through a `captures(none)` root after its call ended.
#guard result t2 "main" == "ub"
-- `strlen` under `memory(none)`.
#guard result t3c "main" == "ub"
-- `strlen` reads unmarked `initializes` bytes: poison, so UB.
#guard result t11 "main" == "ub"
-- `puts` through a `writeonly` parameter; `printf("%s")` under `memory(none)`; `%n` through a
-- `readonly` parameter.
#guard result p1Puts "main" == "ub"
#guard result p1Ps "main" == "ub"
#guard result p1Pn "main" == "ub"
/-- The defined direction: `strlen` and `puts` through a `readonly` parameter. -/
def strRo : String := "
@s = private constant [4 x i8] c\"abc\\00\"
declare i64 @strlen(ptr)
declare i32 @puts(ptr)
define i64 @f(ptr readonly %p) {
  %n = call i64 @strlen(ptr %p)
  %r = call i32 @puts(ptr %p)
  ret i64 %n
}
define i32 @main() {
  %n = call i64 @f(ptr @s)
  %t = trunc i64 %n to i32
  ret i32 %t
}"
#guard result strRo "main" == "3"
#guard stdout strRo "main" == some "abc\n"

/-! ### `initializes` at environment sites -/

def t10 : String := include_str "calls/t10.ll"
def t10b : String := include_str "calls/t10b.ll"
-- A call-site `initializes` on an intrinsic or a built-in: `unsupported`.
#guard result t10 "main" == "unsupported"
#guard result t10b "main" == "unsupported"
/-- A declaration's `initializes`: the environment frame poisons the range at the call
(`poisonInitializes`); the zero oracle writes nothing, so the byte read back is poison. -/
def declInit : String := "
declare void @ext(ptr initializes((0, 4)))
define i32 @main() {
  %a = alloca i32, align 4
  store i32 7, ptr %a, align 4
  call void @ext(ptr %a)
  %v = load i32, ptr %a, align 4
  %c = icmp eq i32 %v, 7
  br i1 %c, label %y, label %n
y:
  ret i32 1
n:
  ret i32 0
}"
#guard result declInit "main" == "ub"
-- Without the attribute, the byte is kept.
#guard result (declInit.replace "ptr initializes((0, 4)))" "ptr)") "main" == "1"

/-! ### libc `memmove` reads its source before writing -/

def t8 : String := include_str "calls/t8.ll"
#guard result t8 "main" == "ub"

/-! ### `inrange` windows modulo `2^64` -/

def t6 : String := include_str "calls/t6.ll"
#guard result t6 "main" == "10"

/-! ### `returned` compares without roots -/

def returnedRoots : String := include_str "calls/returned_roots.ll"
def returnedBitcast : String := include_str "calls/returned_bitcast.ll"
def t7 : String := include_str "calls/t7.ll"
#guard result returnedRoots "main" == "7"
#guard result returnedBitcast "main" == "1"
#guard result t7 "main" == "4"

/-! ### `nofree` on a parameter is checked on the freeing pointer -/

def nfO1 : String := include_str "calls/nf.O1.ll"
def nofreeParam : String := include_str "calls/nofree_param.ll"
-- Freed through another argument aliasing it (Clang -O1 of valid C): defined.
#guard result nfO1 "main" == "0"
#guard result nofreeParam "main" == "0"
/-- Freed through the parameter itself (`nofree`), or through an alias under `nofreeobj`: UB. -/
def nofreeVia (attr arg : String) : String := s!"
declare ptr @malloc(i64)
declare void @free(ptr)
define void @f(ptr {attr} %p, ptr %q) \{
  call void @free(ptr {arg})
  ret void
}
define i32 @main() \{
  %m = call ptr @malloc(i64 4)
  call void @f(ptr %m, ptr %m)
  ret i32 0
}"
#guard result (nofreeVia "nofree" "%p") "main" == "ub"
#guard result (nofreeVia "nofree" "%q") "main" == "0"
#guard result (nofreeVia "nofreeobj" "%q") "main" == "ub"

/-! ### The environment's writes through the module's rooted arguments -/

/-- `@f`'s parameter is `readonly` and handed to an unknown function; `%a` never escaped before. -/
def envWrite : String := "
declare void @ext(ptr)
define void @f(ptr readonly %p) {
  call void @ext(ptr %p)
  ret void
}
define i32 @main() {
  %a = alloca i32, align 4
  store i32 0, ptr %a, align 4
  call void @f(ptr %a)
  %v = load i32, ptr %a, align 4
  ret i32 %v
}"
#guard resultCfg {} envWrite "main" == "0"
-- The environment writes through `%p`: UB.
#guard resultCfg {} envWrite "main" (envOrc [wr 7, 0, 0, 0, 0]) == "ub"
/-- Writing through `%q`, which aliases the `readonly` `%p`, under `memory(argmem: readwrite)`. -/
def envAlias : String := "
declare void @ext(ptr) memory(argmem: readwrite)
define void @f(ptr readonly %p, ptr %q) memory(argmem: readwrite) {
  call void @ext(ptr %q)
  ret void
}
define i32 @main() {
  %a = alloca i32
  store i32 1, ptr %a
  call void @f(ptr %a, ptr %a)
  %v = load i32, ptr %a
  ret i32 %v
}"
-- Defined.
#guard resultCfg {} envAlias "main" (envOrc [wr 7, 0, 0, 0, 0]) == "7"
-- Clang -O1: `readonly` `%p` points at `@G`, which the environment writes through its own name
-- (`@ext()` gets no argument): must stay defined.
def roGlob : String := include_str "calls/ro_glob.O1.ll"
#guard resultCfg {} roGlob "main" (envOrc [wr 9, 0, 0, 0, 0]) == "9"
/-- A `noalias` parameter handed to an unknown function, under the exact `noalias` check: the
environment's write through `%p` is based on it, so `*p += 1` after it is defined. -/
def noaliasEnv : String := "
declare void @ext(ptr)
define i32 @f(ptr noalias %p) {
  call void @ext(ptr %p)
  %v = load i32, ptr %p
  %w = add i32 %v, 1
  store i32 %w, ptr %p
  ret i32 %w
}
define i32 @main() {
  %a = alloca i32
  store i32 1, ptr %a
  %r = call i32 @f(ptr %a)
  ret i32 %r
}"
#guard resultCfg { noaliasExact := true } noaliasEnv "main" (envOrc [wr 7, 0, 0, 0, 0]) == "8"
#guard resultCfg { noaliasExact := true } noaliasEnv "main" == "2"

/-! ### An `initializes` read leaves memory alone

The load through the argument reads poison; memory keeps the byte, so the later load through an
alias reads 5, as LangRef gives it ("If the byte is loaded, return a poison value", nothing
written). -/

def t5 : String := include_str "calls/t5.ll"
#guard result t5 "main" == "5"

/-! ### A global without a memory layout is `unsupported`, not `illFormed` -/

def g4 : String := include_str "calls/g4.ll"
#guard result g4 "main" == "unsupported"

/-! ### Null under `dereferenceable_or_null` includes the address 0 -/

def derefOrNullNoprov : String := "
define i32 @f(ptr dereferenceable_or_null(4) %p) {
  ret i32 1
}
define i32 @main() {
  %p = inttoptr i64 0 to ptr
  %r = call i32 @f(ptr %p)
  ret i32 %r
}"
#guard result derefOrNullNoprov "main" == "1"
#guard result (derefOrNullNoprov.replace "dereferenceable_or_null" "dereferenceable") "main" == "ub"


/-! ## Reads before the write: poison, not UB (`memory(write)`, `argmem: write`, `writeonly`)

LangRef `memory`, the access kind `write`: "the function may still internally read the location
after writing it, as this is not observable. Reading the location prior to writing it results in a
poison value" (`LangRef c46feed:2337-2340`); a `writeonly` parameter is "understood in the same way"
(`LangRef c46feed:1833-1841`). Writes count whoever makes them while the activation runs, a callee's
included (`Act.noteWrite`); the bytes read before the write are poison (`unreadBytes`) for that
read only: the effect check returns them and the reader masks what it reads (`Mem.maskUnread`), so
memory keeps them ("Only writes to the location are observable outside the function call"). -/

/-- A global's block for the unit checks. -/
def kG : BlockMeta := { size := 8, align := 4, addr := 64, kind := .global, live := .alive }

#guard ({ mem := .write } : Act).tracksWrites
#guard ({ argmem := .write } : Act).tracksWrites
#guard ({ params := [{ idx := 0, blk := 3, writeonly := true }] } : Act).tracksWrites
#guard !({ mem := .read } : Act).tracksWrites
-- `noteWrite` marks the bytes written, for an activation that tracks writes only.
#guard (({ mem := .write } : Act).noteWrite Mem.since 3 kG 2 2).wrote 3 3
#guard !(({ mem := .write } : Act).noteWrite Mem.since 3 kG 2 2).wrote 3 4
#guard (({} : Act).noteWrite Mem.since 3 kG 2 2).written = []
-- A 4-byte read after a write of bytes 2..3: bytes 0 and 1 read poison.
#guard unreadBytes Mem.since ⟨3, 0, []⟩ kG 0 4 [({ mem := .write } : Act).noteWrite Mem.since 3 kG 2 2] = [0, 1]
-- Exempt (LangRef: "It is always valid to read and write allocas, and to read global constants"):
-- a constant, the activation's own alloca.
#guard unreadBytes Mem.since ⟨3, 0, []⟩ { kG with kind := .const } 0 4 [{ mem := .write }] = []
#guard unreadBytes Mem.since ⟨3, 0, []⟩ { kG with kind := .stack } 0 4 [{ mem := .write, mark := 3 }] = []
-- A read under `write` is not forbidden; under `none` it is (UB).
#guard !({ mem := .write } : Act).forbids Mem.since false 3 kG false
#guard ({ mem := .none } : Act).forbids Mem.since false 3 kG false

def unread : String := "
@g = global i32 7
declare i32 @strlen(ptr)
define i32 @reread() memory(write) {
  store i32 9, ptr @g
  %v = load i32, ptr @g
  ret i32 %v
}
define i32 @argmemW(ptr %p) memory(argmem: write) {
  %v = load i32, ptr %p
  store i32 5, ptr %p
  %w = load i32, ptr %p
  ret i32 %w
}
define i32 @mainArgmem() {
  %a = alloca i32
  store i32 1, ptr %a
  %r = call i32 @argmemW(ptr %a)
  ret i32 %r
}
define i32 @partial(ptr writeonly %p) {
  store i8 1, ptr %p
  %v = load i32, ptr %p
  ret i32 %v
}
define i32 @mainPartial() {
  %a = alloca i32
  store i32 0, ptr %a
  %r = call i32 @partial(ptr %a)
  ret i32 %r
}
define void @setG() {
  store i32 4, ptr @g
  ret void
}
define i32 @calleeWrites() memory(write) {
  call void @setG()
  %v = load i32, ptr @g
  ret i32 %v
}
define i32 @mainCallee() {
  %r = call i32 @calleeWrites()
  ret i32 %r
}
"

#guard result unread "reread" == "9"
-- A read through the argument before the store is poison (unused); after it, 5.
#guard result unread "mainArgmem" == "5"
-- Bytes 1..3 were not written by `@partial`: the `i32` is poison.
#guard result unread "mainPartial" == "other value"
-- `@setG`'s store, during `@calleeWrites`, is a write of `@g` by it.
#guard result unread "mainCallee" == "4"

/-- The caller's memory after a read before the write: unchanged, for each reader that masks what
it reads (`Mem.maskUnread`); a copy of the bytes read is a write, so the copied poison stays
(`Mem.maskCopied`). -/
def unreadKeeps : String := "
@g = global i32 1799
@h = global i32 0
declare ptr @memcpy(ptr, ptr, i64)
declare void @llvm.memcpy.p0.p0.i64(ptr, ptr, i64, i1)
define i32 @argRead(ptr %p) memory(argmem: write) {
  %v = load i32, ptr %p
  ret i32 %v
}
define i32 @mainArg() {
  %a = alloca i32
  store i32 3, ptr %a
  %r = call i32 @argRead(ptr %a)
  %v = load i32, ptr %a
  ret i32 %v
}
define i32 @mainArgR() {
  %a = alloca i32
  store i32 3, ptr %a
  %r = call i32 @argRead(ptr %a)
  ret i32 %r
}
define void @copyG() memory(write) {
  store i8 9, ptr @g
  call void @llvm.memcpy.p0.p0.i64(ptr @h, ptr @g, i64 4, i1 false)
  ret void
}
define i32 @mainCopySrc() {
  call void @copyG()
  %g1 = getelementptr i8, ptr @g, i64 1
  %v = load i8, ptr %g1
  %z = zext i8 %v to i32
  ret i32 %z
}
define i32 @mainCopyWritten() {
  call void @copyG()
  %v = load i8, ptr @h
  %z = zext i8 %v to i32
  ret i32 %z
}
define i32 @mainCopyUnread() {
  call void @copyG()
  %h1 = getelementptr i8, ptr @h, i64 1
  %v = load i8, ptr %h1
  %z = zext i8 %v to i32
  ret i32 %z
}
define void @libcCopyG() memory(write) {
  %d = call ptr @memcpy(ptr @h, ptr @g, i64 4)
  ret void
}
define i32 @mainLibcSrc() {
  call void @libcCopyG()
  %v = load i32, ptr @g
  ret i32 %v
}
define i32 @mainLibcDst() {
  call void @libcCopyG()
  %v = load i32, ptr @h
  ret i32 %v
}
define i32 @takeByval(ptr byval(i32) align 4 %p) {
  %v = load i32, ptr %p
  ret i32 %v
}
define i32 @byvalW() memory(write) {
  %r = call i32 @takeByval(ptr byval(i32) align 4 @g)
  ret i32 %r
}
define i32 @mainByval() {
  %r = call i32 @byvalW()
  %v = load i32, ptr @g
  ret i32 %v
}
define i32 @mainByvalR() {
  %r = call i32 @byvalW()
  ret i32 %r
}
"

-- `argmem: write`: the read through the argument is poison, the caller's `alloca` keeps its 3.
#guard result unreadKeeps "mainArg" == "3"
#guard result unreadKeeps "mainArgR" == "other value"
-- `llvm.memcpy` under `memory(write)`: the source keeps its bytes (`@g` is 1799, bytes 7 7 0 0);
-- the destination gets the byte written before the copy (9) and poison for the bytes read before
-- the write.
#guard result unreadKeeps "mainCopySrc" == "7"
#guard result unreadKeeps "mainCopyWritten" == "9"
#guard result unreadKeeps "mainCopyUnread" == "other value"
-- The built-in `memcpy` alike.
#guard result unreadKeeps "mainLibcSrc" == "1799"
#guard result unreadKeeps "mainLibcDst" == "other value"
-- A `byval` copy made by a `memory(write)` caller holds poison; the source keeps its value.
#guard result unreadKeeps "mainByval" == "1799"
#guard result unreadKeeps "mainByvalR" == "other value"

/-- LICM's scalar promotion in a `writeonly` function (LLVM's `LICM/scalar-promote.ll`,
`test_hoistable_existing_load_sinkable_store_writeonly`, after LICM): the hoisted load reads
before any write. Called with `%start = 5`, the loop does not run: 5. The function is adapted from
that LLVM test, under LLVM's licence (Apache License v2.0 with LLVM Exceptions,
`corpus/llvm-readings/LICENSE.TXT`). -/
def licmPromote : String := "
define i8 @promoted(ptr dereferenceable(8) %ptr, i8 %start) writeonly {
entry:
  %ptr.promoted = load i8, ptr %ptr, align 1
  br label %loop.header
loop.header:
  %inc1 = phi i8 [ %ptr.promoted, %entry ], [ %inc1, %loop.latch ]
  %i = phi i8 [ %start, %entry ], [ %add, %loop.latch ]
  %cmp = icmp ult i8 %i, 4
  br i1 %cmp, label %loop.latch, label %exit
loop.latch:
  store i8 %inc1, ptr %ptr, align 1
  %add = add i8 %i, %inc1
  br label %loop.header
exit:
  %i.lcssa = phi i8 [ %i, %loop.header ]
  ret i8 %i.lcssa
}
define i32 @main() {
  %a = alloca i64
  store i64 0, ptr %a
  %r = call i8 @promoted(ptr %a, i8 5)
  %z = zext i8 %r to i32
  ret i32 %z
}
"
#guard result licmPromote "main" == "5"
-- Called with `%start = 0`, the loop adds the poison it read: `br` on poison, UB in LLVM too.
#guard result (licmPromote.replace "i8 5)" "i8 0)") "main" == "ub"

end LLVM2Lean.Tests.IR.Sem.BasedOn
