import LLVM2Lean.Tests.IR.Sem.EndToEnd

/-!
# Regressions of the frame semantics

Each program exercises one rule of `IR/Sem/{Frame,Step,Env,Run}` that a review of those modules
found broken; the expected verdict is llubi 23.1.3's, except `returned`, `noreturn` and `resume` in
a `nounwind` function, which llubi does not check (docs: limits, "What llubi does not check") and
LangRef makes UB.
-/

namespace LLVM2Lean.Tests.IR.Sem.Regress

open LLVM2Lean FVM LLVM2Lean.IR LLVM2Lean.Tests.IR.Sem.EndToEnd

def inv2 : String := "
define i32 @f(i32 %x) {
  ret i32 %x
}
define i32 @main() personality ptr @__gxx_personality_v0 {
entry:
  %a = add i32 100, 0
  %r = invoke i32 @f(i32 5) to label %ok unwind label %lp
ok:
  %t = add i32 %a, 1
  %u = add i32 %t, %r
  ret i32 %u
lp:
  %e = landingpad { ptr, i32 } cleanup
  ret i32 -1
}
declare i32 @__gxx_personality_v0(...)
"

#guard result (runText inv2 "main") == "106"

def invphi : String := "
define i32 @f(i32 %x) {
  ret i32 %x
}
define i32 @main() personality ptr @__gxx_personality_v0 {
entry:
  %c = add i32 0, 0
  %b = icmp eq i32 %c, 0
  br i1 %b, label %l1, label %l2
l1:
  %r1 = invoke i32 @f(i32 10) to label %join unwind label %lp
l2:
  %r2 = invoke i32 @f(i32 20) to label %join unwind label %lp
join:
  %p = phi i32 [ %r1, %l1 ], [ %r2, %l2 ]
  %q = add i32 %p, 3
  ret i32 %q
lp:
  %e = landingpad { ptr, i32 } cleanup
  ret i32 -1
}
declare i32 @__gxx_personality_v0(...)
"

#guard result (runText invphi "main") == "13"

def invvoid : String := "
define void @g() {
  ret void
}
define i32 @main() personality ptr @__gxx_personality_v0 {
entry:
  %a = add i32 100, 0
  invoke void @g() to label %ok unwind label %lp
ok:
  %t = add i32 %a, 1
  %u = add i32 %t, 1
  ret i32 %u
lp:
  %e = landingpad { ptr, i32 } cleanup
  ret i32 -1
}
declare i32 @__gxx_personality_v0(...)
"

#guard result (runText invvoid "main") == "102"

def indmis : String := "
define void @g() {
  ret void
}
define i32 @main() {
  %p = getelementptr i8, ptr @g, i64 0
  %r = call i32 %p()
  ret i32 %r
}
"

-- A call at another type than its (defined) callee's: target-specific in LangRef, `unsupported`.
#guard (match runText indmis "main" with
  | .ok (.error (.unsupported why)) => (why.splitOn "mismatched function type").length > 1
  | _ => false)

def noundef : String := "
define i32 @f(i32 noundef %x) {
  ret i32 0
}
define i32 @main() {
  %r = call i32 @f(i32 noundef poison)
  ret i32 %r
}
"

#guard result (runText noundef "main") == "ub"

def deref : String := "
define i32 @f(ptr dereferenceable(4) %p) {
  ret i32 0
}
define i32 @main() {
  %r = call i32 @f(ptr null)
  ret i32 %r
}
"

#guard result (runText deref "main") == "ub"

def rangemd : String := "
define i32 @f() {
  ret i32 7
}
define i32 @main() {
  %r = call i32 @f(), !range !0
  %c = icmp eq i32 %r, 7
  br i1 %c, label %a, label %b
a:
  ret i32 1
b:
  ret i32 2
}
!0 = !{i32 0, i32 2}
"

#guard result (runText rangemd "main") == "ub"

def returned : String := "
define i32 @f(i32 returned %x) {
  ret i32 5
}
define i32 @main() {
  %r = call i32 @f(i32 3)
  ret i32 %r
}
"

-- UB, LLVM 23.1.6's reading (docs: readings of LangRef, "A result other than the returned
-- argument").
#guard (match runText returned "main" with
  | .ok (.error (.ub why)) =>
    (why.splitOn "returned: the result is not the argument").length > 1
  | _ => false)

def noreturn : String := "
define void @f() noreturn {
  ret void
}
define i32 @main() {
  call void @f()
  ret i32 3
}
"

#guard result (runText noreturn "main") == "ub"

def nounwindresume : String := "
define void @thr() nounwind personality ptr @__gxx_personality_v0 {
  %p0 = insertvalue { ptr, i32 } poison, ptr null, 0
  %p1 = insertvalue { ptr, i32 } %p0, i32 7, 1
  resume { ptr, i32 } %p1
}
declare i32 @__gxx_personality_v0(...)
define i32 @main() personality ptr @__gxx_personality_v0 {
entry:
  invoke void @thr() to label %ok unwind label %lp
ok:
  ret i32 0
lp:
  %e = landingpad { ptr, i32 } cleanup
  ret i32 9
}
"

#guard result (runText nounwindresume "main") == "ub"

def lifetime : String := "
declare void @llvm.lifetime.start.p0(ptr)
declare void @llvm.lifetime.end.p0(ptr)
define i32 @main() {
  %a = alloca i32
  store i32 1, ptr %a
  call void @llvm.lifetime.start.p0(ptr %a)
  store i32 5, ptr %a
  %v = load i32, ptr %a
  call void @llvm.lifetime.end.p0(ptr %a)
  ret i32 %v
}
"

#guard result (runText lifetime "main") == "ub"

/-- `byval`: the callee writes its copy, the caller's `%a` keeps 1 (`IR.makeCopies`). -/
def byval : String := "
define i32 @g(ptr byval(i32) align 4 %p) {
  store i32 7, ptr %p
  ret i32 0
}
define i32 @main() {
  %a = alloca i32
  store i32 1, ptr %a
  %r = call i32 @g(ptr byval(i32) align 4 %a)
  %v = load i32, ptr %a
  ret i32 %v
}
"

#guard result (runText byval "main") == "1"

/-! ## Call-site return attributes on intrinsic results: checked as for any other callee, before the
metadata. -/

/-- `range` on an intrinsic result: 7 is outside `[0, 5)`, so `%r` is poison and `br` on it UB. -/
def intrRange : String := "
declare i32 @llvm.umin.i32(i32, i32)
define i32 @main() {
entry:
  %r = call range(i32 0, 5) i32 @llvm.umin.i32(i32 7, i32 9)
  %c = icmp eq i32 %r, 7
  br i1 %c, label %t, label %f
t:
  ret i32 1
f:
  ret i32 2
}
"

#guard result (runText intrRange "main") == "ub"

/-- `noundef` on a poison intrinsic result is UB. -/
def intrNoundef : String := "
declare i32 @llvm.smax.i32(i32, i32)
define i32 @main() {
entry:
  %r = call noundef i32 @llvm.smax.i32(i32 poison, i32 1)
  ret i32 0
}
"

#guard result (runText intrNoundef "main") == "ub"

/-- The same `range` on an intrinsic and on a defined identity function give the same verdict
(the result is poison; returning it from `main` is not a defined `i32`). -/
def intrRangeRet : String := "
declare i32 @llvm.umax.i32(i32, i32)
define i32 @main() {
  %r = call range(i32 0, 2) i32 @llvm.umax.i32(i32 5, i32 1)
  ret i32 %r
}
"

def fnRangeRet : String := "
define i32 @id(i32 %x) { ret i32 %x }
define i32 @main() {
  %r = call range(i32 0, 2) i32 @id(i32 5)
  ret i32 %r
}
"

#guard result (runText intrRangeRet "main") == "other value"
#guard result (runText fnRangeRet "main") == "other value"


/-! ## Function attributes on definitions and call sites: a uniform `memory(...)` and `nofree` limit
the whole activation, its callees included; the stack blocks it makes and reads of constants are
exempt (LangRef `memory`). -/

/-- The run of `fname` at configuration `cfg`. -/
def runCfg (cfg : SemCfg) (src fname : String) : Except String (Except Outcome Ret) := do
  let m ← Frontend.elaborateText src
  m.wf
  let some f := m.funcs.findIdx? (·.name == fname) | throw s!"no function {fname}"
  match runAt cfg m f [] with
  | .ret _ (r, _) => return r
  | .div _ => throw "diverges"

/-- An unsupported outcome. -/
def isUnsupported (r : Except String (Except Outcome Ret)) : Bool :=
  r matches .ok (.error (.unsupported _))

def memReadStore : String := "
@g = global i32 0
define void @f() memory(read) {
  store i32 1, ptr @g
  ret void
}
define i32 @main() {
  call void @f()
  %v = load i32, ptr @g
  ret i32 %v
}
"

#guard result (runText memReadStore "main") == "ub"

/-- A call-site `memory(read)` limits a callee without the attribute. -/
def siteMemRead : String := "
@g = global i32 0
define void @f() {
  store i32 1, ptr @g
  ret void
}
define i32 @main() {
  call void @f() memory(read)
  %v = load i32, ptr @g
  ret i32 %v
}
"

#guard result (runText siteMemRead "main") == "ub"

/-- The limit covers the callees of the activation. -/
def memReadCallee : String := "
@g = global i32 0
define void @w() {
  store i32 1, ptr @g
  ret void
}
define void @f() memory(read) {
  call void @w()
  ret void
}
define i32 @main() {
  call void @f()
  ret i32 0
}
"

#guard result (runText memReadCallee "main") == "ub"

/-- `memory(read)` allows reads of visible memory. -/
def memReadLoad : String := "
@g = global i32 4
define i32 @f() memory(read) {
  %v = load i32, ptr @g
  ret i32 %v
}
define i32 @main() {
  %r = call i32 @f()
  ret i32 %r
}
"

#guard result (runText memReadLoad "main") == "4"

/-- `memory(none)` allows the function's own allocas and reads of constants. -/
def memNoneLocal : String := "
@c = constant i32 7
define i32 @f(i32 %x) memory(none) {
  %a = alloca i32
  store i32 %x, ptr %a
  %v = load i32, ptr %a
  %k = load i32, ptr @c
  %s = add i32 %v, %k
  ret i32 %s
}
define i32 @main() {
  %r = call i32 @f(i32 5)
  ret i32 %r
}
"

#guard result (runText memNoneLocal "main") == "12"

/-- `memory(none)`: a read of a caller's alloca, which LangRef's exemption of the function's own
allocas does not cover, is a read under the right `none`, to which LangRef gives no consequence
but LLVM 23.1.6's reading does: UB (`StG.noneRead`, docs: readings of LangRef, "Reads under a
memory(...) right none"). -/
def memNoneCallerAlloca : String := "
define i32 @f(ptr %p) memory(none) {
  %v = load i32, ptr %p
  ret i32 %v
}
define i32 @main() {
  %a = alloca i32
  store i32 3, ptr %a
  %r = call i32 @f(ptr %a)
  ret i32 %r
}
"

#guard match runText memNoneCallerAlloca "main" with
  | .ok (.error (.ub w)) =>
    (w.splitOn "memory(...): the function reads memory its memory(...) gives the right none").length > 1
  | _ => false

/-- `memory(none)`: a memory intrinsic writing visible memory is UB. -/
def memNoneMemset : String := "
@g = global i32 0
declare void @llvm.memset.p0.i64(ptr, i8, i64, i1)
define void @f() memory(none) {
  call void @llvm.memset.p0.i64(ptr @g, i8 1, i64 4, i1 false)
  ret void
}
define i32 @main() {
  call void @f()
  ret i32 0
}
"

#guard result (runText memNoneMemset "main") == "ub"

/-- Under `memory(write)`, a read of visible memory before the function writes it reads poison
(LangRef `memory`), not UB: the function returns poison. -/
def memWriteLoad : String := "
@g = global i32 4
define i32 @f() memory(write) {
  %v = load i32, ptr @g
  ret i32 %v
}
define i32 @main() {
  %r = call i32 @f()
  ret i32 %r
}
"

#guard result (runText memWriteLoad "main") == "other value"

/-- A `memory(...)` that tells location kinds apart is checked with "based on" roots: a store
through the argument is argument memory (`LLVM2Lean/Tests/IR/Sem/BasedOn.lean` has the UB cases). -/
def memArgmem : String := "
define void @f(ptr %p) memory(argmem: readwrite) {
  store i32 1, ptr %p
  ret void
}
define i32 @main() {
  %a = alloca i32
  call void @f(ptr %a)
  ret i32 0
}
"

#guard result (runText memArgmem "main") == "0"

/-- `speculatable` on a definition: unsupported. -/
def specDef : String := "
define i32 @f() speculatable {
  ret i32 1
}
define i32 @main() {
  %r = call i32 @f()
  ret i32 %r
}
"

#guard isUnsupported (runText specDef "main")

/-- A call-site `noreturn` whose callee returns is UB. -/
def siteNoreturn : String := "
define i32 @f() {
  ret i32 1
}
define i32 @main() {
  %r = call i32 @f() noreturn
  ret i32 %r
}
"

#guard result (runText siteNoreturn "main") == "ub"

/-! ## Call-site `returned`, one check for all attribute sources, `dereferenceable` after the pop -/

def siteReturned : String := "
define i32 @f(i32 %x) {
  ret i32 7
}
define i32 @main() {
  %r = call i32 @f(i32 returned 3)
  ret i32 %r
}
"

-- LangRef gives a broken `returned` no consequence, but LLVM 23.1.6 replaces the call's result by
-- the argument: UB (`callResult`; docs: readings of LangRef, "A result other than the returned
-- argument").
#guard (match runText siteReturned "main" with
  | .ok (.error (.ub why)) =>
    (why.splitOn "returned: the call's result is not its argument").length > 1
  | _ => false)

def siteReturnedOk : String := "
define i32 @f(i32 %x) {
  ret i32 %x
}
define i32 @main() {
  %r = call i32 @f(i32 returned 3)
  ret i32 %r
}
"

#guard result (runText siteReturnedOk "main") == "3"

/-- Call-site `noundef`, callee `range`: the range makes the argument poison, so `noundef` is UB,
whichever side carries which attribute. -/
def splitAttrs : String := "
define i32 @g(i32 range(i32 0, 5) %x) {
  ret i32 0
}
define i32 @main() {
  %r = call i32 @g(i32 noundef 10)
  ret i32 %r
}
"

def splitAttrs2 : String := "
define i32 @g(i32 noundef %x) {
  ret i32 0
}
define i32 @main() {
  %r = call i32 @g(i32 range(i32 0, 5) 10)
  ret i32 %r
}
"

#guard result (runText splitAttrs "main") == "ub"
#guard result (runText splitAttrs2 "main") == "ub"

/-- Call-site `noundef` and `!range` metadata on the result, in both directions. -/
def mdOrder : String := "
define i32 @f() {
  ret i32 10
}
define i32 @main() {
  %r = call noundef i32 @f(), !range !0
  ret i32 0
}
!0 = !{i32 0, i32 5}
"

def mdOrder2 : String := "
define i32 @f() {
  ret i32 10
}
define i32 @main() {
  %r = call noundef range(i32 0, 5) i32 @f()
  ret i32 0
}
"

#guard result (runText mdOrder "main") == "ub"
#guard result (runText mdOrder2 "main") == "ub"
-- `!noundef` on a call is invalid IR (LLVM's verifier: "noundef applies only to load
-- instructions"); the front end rejects it.
#guard match runText (mdOrder2.replace "call noundef range(i32 0, 5) i32 @f()"
    "call range(i32 0, 5) i32 @f(), !noundef !0" ++ "!0 = !{}\n") "main" with
  | .error e => (e.splitOn "noundef applies only to load instructions").length > 1
  | .ok _ => false

/-- The callee's `noundef` result meets the call site's `range`: poison, then UB. -/
def retSplit : String := "
define noundef i32 @f() {
  ret i32 10
}
define i32 @main() {
  %r = call range(i32 0, 5) i32 @f()
  ret i32 0
}
"

#guard result (runText retSplit "main") == "ub"

/-- `dereferenceable` on a returned local is checked after the callee's frame is popped: the local
is dead, not freed, and a dead block's bytes can be loaded (poison) without UB, so the check
passes. -/
def retDeref : String := "
define dereferenceable(4) ptr @f() {
  %a = alloca i32
  ret ptr %a
}
define i32 @main() {
  %p = call ptr @f()
  ret i32 0
}
"

#guard result (runText retDeref "main") == "0"

/-- `sret`: the slot is checked at the call (`IR.abiCheck`); a fitting, aligned one is fine. -/
def sretArg : String := "
%struct.S = type { i32, i32 }
define void @mk(ptr sret(%struct.S) align 4 %out) {
  store i32 1, ptr %out
  ret void
}
define i32 @main() {
  %s = alloca %struct.S
  call void @mk(ptr sret(%struct.S) align 4 %s)
  ret i32 0
}
"

#guard result (runText sretArg "main") == "0"

/-! ## `tail` calls hide the caller's stack -/

def tailHide (entry : String) : String := s!"
define i32 @rd(ptr %p) \{
  %v = load i32, ptr %p
  ret i32 %v
}
define i32 @id(i32 %x) \{
  ret i32 %x
}
define i32 @bad() \{
  %a = alloca i32
  store i32 42, ptr %a
  %r = tail call i32 @rd(ptr %a)
  ret i32 %r
}
define i32 @good() \{
  %a = alloca i32
  store i32 42, ptr %a
  %r = tail call i32 @id(i32 1)
  %v = load i32, ptr %a
  %s = add i32 %v, %r
  ret i32 %s
}
define i32 @main() \{
  %g = call i32 @{entry}()
  ret i32 %g
}
"

#guard result (runText (tailHide "good") "main") == "43"
-- The `tail` callee loads from its caller's alloca: UB, the call passing no `byval` argument, which
-- LLVM reads as not accessing it (`Mem.tailAllocaMsg`; `corpus/llvm-readings/c01-tail-hide.ll`).
#guard (runText (tailHide "bad") "main") matches .ok (.error (.ub _))

/-- A `tail` memory intrinsic may not read the caller's alloca: UB, which LLVM's DSE exploits
(`corpus/llvm-readings/c44-tail-memcpy.ll`). -/
def tailMemcpy : String := "
@g = global [4 x i8] zeroinitializer, align 4
declare void @llvm.memcpy.p0.p0.i64(ptr, ptr, i64, i1)
define void @f() {
  %a = alloca i32
  store i32 42, ptr %a
  tail call void @llvm.memcpy.p0.p0.i64(ptr @g, ptr %a, i64 4, i1 false)
  ret void
}
define i32 @main() {
  call void @f()
  %v = load i32, ptr @g
  ret i32 %v
}
"

#guard (runText tailMemcpy "main") matches .ok (.error (.ub _))
#guard result (runText (tailMemcpy.replace "tail call void @llvm.memcpy" "call void @llvm.memcpy")
  "main") == "42"

/-! ## `indirectbr` and the `llvm.memmove` bulk guard -/

/-- `%b` is reachable (from `entry`), so its address may be taken. -/
def ibr (targets : String) : String := s!"
define i32 @main() \{
entry:
  %c = add i32 0, 1
  %t = icmp eq i32 %c, 1
  br i1 %t, label %go, label %b
go:
  %p = select i1 %t, ptr blockaddress(@main, %b), ptr blockaddress(@main, %a)
  indirectbr ptr %p, [{targets}]
a:
  ret i32 1
b:
  ret i32 2
}
"

#guard result (runText (ibr "label %a, label %b") "main") == "2"
#guard result (runText (ibr "label %a") "main") == "ub"

def memmoveBig : String := "
declare void @llvm.memmove.p0.p0.i64(ptr, ptr, i64, i1)
define i32 @main() {
  %a = alloca [8 x i8]
  %b = alloca [8 x i8]
  call void @llvm.memmove.p0.p0.i64(ptr %a, ptr %b, i64 8, i1 false)
  ret i32 0
}
"

#guard isUnsupported (runCfg { bulkLimit := some 4 } memmoveBig "main")
#guard result (runCfg { bulkLimit := some 8 } memmoveBig "main") == "0"

/-! ## `alloca`: initial liveness by SSA name, static by an integer-literal count -/

/-- Sibling blocks share de Bruijn levels; only `%b` is an operand of `lifetime.start`. -/
def siblingAllocas : String := "
declare void @llvm.lifetime.start.p0(ptr)
declare void @llvm.lifetime.end.p0(ptr)
define i32 @main() {
entry:
  %c = icmp eq i32 0, 0
  br i1 %c, label %l, label %r
l:
  %a = alloca i32, align 4
  store i32 1, ptr %a, align 4
  %v = load i32, ptr %a, align 4
  ret i32 %v
r:
  %b = alloca i32, align 4
  call void @llvm.lifetime.start.p0(ptr %b)
  store i32 2, ptr %b, align 4
  %w = load i32, ptr %b, align 4
  call void @llvm.lifetime.end.p0(ptr %b)
  ret i32 %w
}
"

#guard result (runText siblingAllocas "main") == "1"

/-- A lifetime marker on a `getelementptr` is ill-formed (LangRef; `llvm-as` rejects it). -/
def lifetimeGep : String := "
declare void @llvm.lifetime.start.p0(ptr)
define i32 @main() {
entry:
  %a = alloca [2 x i32], align 4
  %g = getelementptr inbounds i8, ptr %a, i64 4
  store i32 5, ptr %a, align 4
  call void @llvm.lifetime.start.p0(ptr %g)
  %v = load i32, ptr %a, align 4
  ret i32 %v
}
"

#guard (result (runText lifetimeGep "main")).startsWith "error:"

/-- A variable-count `alloca` in the entry block (a Clang `-O0` VLA) is dynamic: the x86 cost
model charges it (the `.su` frame size does not include it). -/
def vla (count : String) : String := s!"
define i32 @main() \{
entry:
  %n = add i64 1000, 0
  %vla = alloca i32, i64 {count}, align 16
  store i32 7, ptr %vla, align 4
  %v = load i32, ptr %vla, align 4
  ret i32 %v
}
"

def x86Budget : SemCfg := { budget := some 100, cost := FrameCost.x86 (fun _ => 0) (fun _ => 0) }

#guard runCfg x86Budget (vla "%n") "main" matches .ok (.error .stackOverflow)
#guard result (runCfg x86Budget (vla "1000") "main") == "7"

/-! ## Pointer bytes read as an integer give the address -/

def ptrAsInt : String := "
define i32 @main() {
entry:
  %p = alloca ptr, align 8
  %a = alloca i32, align 4
  store ptr %a, ptr %p, align 8
  %i = load i64, ptr %p, align 8
  %j = ptrtoint ptr %a to i64
  %c = icmp eq i64 %i, %j
  br i1 %c, label %t, label %f
t:
  ret i32 1
f:
  ret i32 2
}
"

#guard result (runText ptrAsInt "main") == "1"

/-! ## `unnamed_addr` constants may be merged or duplicated -/

def unnamedCmp (rhs : String) : String := s!"
@a = private unnamed_addr constant [3 x i8] c\"hi\\00\"
@b = private unnamed_addr constant [3 x i8] c\"hi\\00\"
define i32 @main() \{
  %c = icmp eq ptr @a, {rhs}
  %r = zext i1 %c to i32
  ret i32 %r
}
"

-- Two equal `unnamed_addr` strings may be one: the comparison is not determined.
#guard isUnsupported (runText (unnamedCmp "@b") "main")
-- A comparison with null is (an object is never at address 0).
#guard result (runText (unnamedCmp "null") "main") == "0"

def unnamedPtrtoint : String := "
@a = private unnamed_addr constant [3 x i8] c\"hi\\00\"
define i32 @main() {
  %i = ptrtoint ptr @a to i64
  %r = trunc i64 %i to i32
  ret i32 %r
}
"

#guard isUnsupported (runText unnamedPtrtoint "main")

-- A `returned` parameter whose type the return type cannot losslessly bitcast to is ill-formed
-- (LLVM's verifier); a same-size vector is allowed.
#guard (result (runText "
define i64 @f(<2 x i16> returned %x) {
  ret i64 0
}
define i32 @main() {
  ret i32 0
}
" "main")).startsWith "error:"
#guard result (runText "
define <2 x i32> @f(<4 x i16> returned %x) {
  %y = bitcast <4 x i16> %x to <2 x i32>
  ret <2 x i32> %y
}
define i32 @main() {
  ret i32 0
}
" "main") == "0"


/-! ## Global alignment, initialiser padding, `x86_fp80` literals, asm barriers

Reductions of programs of GCC's torture suite that were defined natively and not here. -/

/-- A global without `align` gets LLVM's preferred alignment (GCC torture `20071120-1` at O1/O2,
reduced): 16 for one larger than 128 bits, so the `align 16` load is aligned under every layout
(`IR.Global.blockAlign`). -/
def globalPref16 : String := "
@g = internal global [32 x i8] zeroinitializer
define i32 @main() {
  %v = load i32, ptr getelementptr inbounds (i8, ptr @g, i64 16), align 16
  ret i32 %v
}
"
#guard result (runText globalPref16 "main") == "0"
-- `linkonce_odr`: another module's definition may be kept, so only the ABI alignment (1) holds.
#guard result (runText (globalPref16.replace "internal global" "linkonce_odr global") "main") ==
  "ub"
-- With an `align` at least the ABI alignment, that alignment.
#guard result (runText (globalPref16.replace "zeroinitializer" "zeroinitializer, align 4") "main")
  == "ub"

/-- An `align` below the type's ABI alignment, on a definition outside a section: LLVM raises it
to the ABI alignment (`DataLayout::getPreferredAlign`), so the `align 4` load of an `i32` declared
`align 1` is aligned. -/
def globalAbiRaise : String := "
@g = global i32 7, align 1
define i32 @main() {
  %v = load i32, ptr @g, align 4
  ret i32 %v
}
"
#guard result (runText globalAbiRaise "main") == "7"
-- In a section the `align` is honoured exactly.
#guard result (runText (globalAbiRaise.replace "i32 7, align 1" "i32 7, section \"s\", align 1")
  "main") == "ub"
-- `linkonce_odr`: another module's definition may be kept, so only its `align` holds.
#guard result (runText (globalAbiRaise.replace "global i32" "linkonce_odr global i32") "main") ==
  "ub"

/-- The padding of a `zeroinitializer` struct global is zero (GCC torture `921117-1`, reduced): the
`i64` over bytes 0..7, padding byte 3 included, is 0. -/
def zeroPad : String := "
%struct.s = type { [3 x i8], i32 }
@g = dso_local global %struct.s zeroinitializer, align 4
define i32 @main() {
entry:
  %v = load i64, ptr @g, align 4
  %c = icmp eq i64 %v, 0
  br i1 %c, label %a, label %b
a:
  ret i32 0
b:
  ret i32 1
}
"
#guard result (runText zeroPad "main") == "0"
-- A non-zero initialiser's padding is zero too: `{ i8 1, i32 2 }` is `01 00 00 00 02 00 00 00`.
#guard result (runText ((zeroPad.replace "%struct.s zeroinitializer"
    "{ i8, i32 } { i8 1, i32 2 }").replace "icmp eq i64 %v, 0" "icmp eq i64 %v, 8589934593")
  "main") == "0"
-- A `store` of the same struct writes poison padding (LangRef: "padding is filled with undef").
def storePad : String := "
%struct.s = type { [3 x i8], i32 }
define i32 @main() {
entry:
  %p = alloca %struct.s, align 8
  store %struct.s zeroinitializer, ptr %p, align 8
  %v = load i64, ptr %p, align 8
  %c = icmp eq i64 %v, 0
  br i1 %c, label %a, label %b
a:
  ret i32 0
b:
  ret i32 1
}
"
#guard result (runText storePad "main") == "ub"

/-- A decimal `x86_fp80` constant, as LLVM 23 prints it: `5.25` is `0x4001A800000000000000`, whose
top 16 bits are 16385. -/
def fp80Global : String := "
@x = global x86_fp80 5.250000e+00
define i32 @main() {
  %v = load i80, ptr @x
  %h = lshr i80 %v, 64
  %r = trunc i80 %h to i32
  ret i32 %r
}
"
#guard result (runText fp80Global "main") == "16385"

/-- An empty inline-assembly barrier in a loop (GCC torture idiom `asm volatile ("" ::: "memory")`):
a no-op step. -/
def asmBarrierLoop : String := "
define i32 @main() {
entry:
  br label %loop
loop:
  %i = phi i32 [ 0, %entry ], [ %n, %loop ]
  call void asm sideeffect \"\", \"~{memory},~{dirflag},~{fpsr},~{flags}\"()
  %n = add i32 %i, 1
  %c = icmp eq i32 %n, 5
  br i1 %c, label %done, label %loop
done:
  ret i32 %n
}
"
#guard result (runText asmBarrierLoop "main") == "5"

end LLVM2Lean.Tests.IR.Sem.Regress
