import LLVM2Lean.IR.Sjlj.Capture
import LLVM2Lean.Frontend.LLDef

/-!
# Tests of the landing's static analyses (`IR.Sjlj.Capture`)

Each case is a function of one module, read by the front end: the capture scan with its
fixpoint over the module's definitions, the landing rule's facts at a call, the scope rule's levels on a loop, the save
point's `alloca` test, the volatile exemption, call-slot destinations and the globals a function owns.
-/

namespace LLVM2Lean.Tests.IR.Sjlj.Capture
open LLVM2Lean.IR LLVM2Lean.IR.Sjlj

ll_def capLL "
target datalayout = \"e-m:e-p270:32:32-p271:32:32-p272:64:64-i64:64-i128:128-f80:128-n8:16:32:64-S128\"
target triple = \"x86_64-unknown-linux-gnu\"
@gp = global ptr null
@own = internal global i32 0
@shared = internal global i32 0
declare void @use(ptr)
declare void @g()
declare void @peek(ptr) memory(read)
declare noalias ptr @mk(i64)
declare i32 @rec(ptr) returns_twice
declare void @llvm.memcpy.p0.p0.i64(ptr, ptr, i64, i1)
define void @keep(ptr %p) {
  store ptr %p, ptr @gp
  ret void
}
define void @wrap(ptr %p) {
  call void @keep(ptr %p)
  ret void
}
define void @nokeep(ptr %p) {
  store i32 1, ptr %p
  ret void
}
define void @toDecl() {
  %x = alloca i32
  call void @use(ptr %x)
  call void @g()
  ret void
}
define void @toGlobal() {
  %x = alloca i32
  %q = getelementptr i8, ptr %x, i64 1
  store ptr %q, ptr @gp
  call void @g()
  ret void
}
define void @notCounted(ptr %fp) {
  %x = alloca i32
  %s = alloca ptr
  store ptr %x, ptr %s
  call void %fp(ptr %x)
  call void @g()
  ret void
}
define void @viaDefs() {
  %x = alloca i32
  %y = alloca i32
  call void @wrap(ptr %x)
  call void @nokeep(ptr %y)
  call void @g()
  ret void
}
define void @readOnly() {
  %x = alloca i32
  call void @peek(ptr %x)
  ret void
}
define void @objects(ptr noalias %p, ptr %q) {
  %h = call ptr @mk(i64 4)
  %r = call i32 @rec(ptr %h)
  ret void
}
define i32 @loop(i32 %n) {
entry:
  %a = add i32 %n, 1
  br label %head
head:
  %i = phi i32 [ 0, %entry ], [ %i2, %head ]
  %b = add i32 %i, 1
  %c = add i32 %a, 2
  %i2 = add i32 %i, 1
  %cmp = icmp slt i32 %i2, %n
  br i1 %cmp, label %head, label %exit
exit:
  %d = add i32 %a, 3
  %e = add i32 %b, %d
  ret i32 %e
}
define void @vla(i64 %n) {
  %buf = alloca [200 x i8]
  %r = call i32 @rec(ptr %buf)
  %v = alloca i8, i64 %n
  call void @use(ptr %v)
  ret void
}
define void @novla() {
  %buf = alloca [200 x i8]
  %r = call i32 @rec(ptr %buf)
  ret void
}
define void @vlaLoop(i64 %n) {
entry:
  br label %body
body:
  %v = alloca i8, i64 %n
  %r = call i32 @rec(ptr %v)
  br label %body
}
define i32 @vol() {
  %x = alloca i32
  %y = alloca i32
  store volatile i32 1, ptr %x
  %v = load volatile i32, ptr %x
  store i32 2, ptr %y
  call void @g()
  ret i32 %v
}
define void @slot() {
  %tmp = alloca i32
  %dst = alloca i32
  %other = alloca i32
  call void @use(ptr %tmp)
  call void @llvm.memcpy.p0.p0.i64(ptr %dst, ptr %tmp, i64 4, i1 false)
  call void @use(ptr %other)
  ret void
}
define void @ownA() {
  store i32 1, ptr @own
  %v = load i32, ptr @shared
  ret void
}
define void @ownB() {
  store i32 2, ptr @shared
  ret void
}
declare i32 @__gxx_personality_v0(...)
define void @inv() personality ptr @__gxx_personality_v0 {
entry:
  %x = alloca i32
  invoke void @use(ptr %x) to label %ok unwind label %lp
ok:
  call void @g()
  ret void
lp:
  %e = landingpad { ptr, i32 } cleanup
  resume { ptr, i32 } %e
}
define void @intoCaptured() {
  %x = alloca i32
  %s = alloca ptr
  store ptr %x, ptr %s
  call void @use(ptr %s)
  call void @g()
  ret void
}
define void @chain() {
  %x = alloca i32
  %s = alloca ptr
  %t = alloca ptr
  store ptr %x, ptr %s
  store ptr %s, ptr %t
  store ptr %t, ptr @gp
  call void @g()
  ret void
}
define void @capturedLate() {
  %x = alloca i32
  %s = alloca ptr
  store ptr %x, ptr %s
  call void @g()
  call void @use(ptr %s)
  ret void
}
define void @cycle() {
  %x = alloca ptr
  %y = alloca ptr
  store ptr %x, ptr %y
  store ptr %y, ptr %x
  call void @g()
  ret void
}
define void @mixed(i1 %c) {
  %x = alloca i32
  %s = alloca ptr
  %u = alloca ptr
  call void @use(ptr %s)
  %p = select i1 %c, ptr %s, ptr %u
  store ptr %x, ptr %p
  call void @g()
  ret void
}
define void @keepVia(ptr %p) {
  %s = alloca ptr
  store ptr %p, ptr %s
  call void @use(ptr %s)
  ret void
}
define void @keepViaLate(ptr %p) {
  %s = alloca ptr
  store ptr %p, ptr %s
  call void @g()
  call void @use(ptr %s)
  ret void
}
"

/-- The definition named `n` of the test module. -/
def fnNamed (n : String) : Func := (capLL.funcs.find? (·.name == n)).getD default

/-- The `FnId` of the definition named `n`. -/
def idNamed (n : String) : FnId := (capLL.funcs.findIdx? (·.name == n)).getD 0

/-! ## The capture scan -/

-- An alloca passed to a declaration is captured before the next call, not before its own.
#guard originOf? capLL (fnNamed "toDecl") 0 0 == some (.alloca (0, 0))
#guard capturedBefore capLL (fnNamed "toDecl") (.alloca (0, 0)) (0, 2)
#guard !capturedBefore capLL (fnNamed "toDecl") (.alloca (0, 0)) (0, 1)
#guard argReaches capLL (fnNamed "toDecl") (.alloca (0, 0)) (0, 1)
#guard !argReaches capLL (fnNamed "toDecl") (.alloca (0, 0)) (0, 2)

-- A pointer into the alloca stored to a global is a capture, through the `getelementptr`.
#guard capturedBefore capLL (fnNamed "toGlobal") (.alloca (0, 0)) (0, 3)

-- An indirect call's argument and a store into another alloca do not count, but either lets a
-- later call write the alloca; a position that holds no call writes nothing.
#guard originOf? capLL (fnNamed "notCounted") 0 1 == some (.alloca (0, 0))
#guard originOf? capLL (fnNamed "notCounted") 0 0 == none
#guard !capturedBefore capLL (fnNamed "notCounted") (.alloca (0, 0)) (0, 4)
#guard !argReaches capLL (fnNamed "notCounted") (.alloca (0, 0)) (0, 3)
#guard mayWrite capLL (fnNamed "notCounted") (.alloca (0, 0)) (0, 4)
#guard !mayWrite capLL (fnNamed "notCounted") (.alloca (0, 0)) (0, 2)

-- A store into an alloca counts when that alloca is captured at the call or before it on every
-- path (SROA then keeps the store), through a chain of allocas too; not when the alloca is
-- captured only after the call, nor in a cycle of allocas, nor through a pointer that may point
-- into an alloca not captured. The alloca's own capture at the call itself counts.
#guard capturedBefore capLL (fnNamed "intoCaptured") (.alloca (0, 0)) (0, 4)
#guard capturedBefore capLL (fnNamed "intoCaptured") (.alloca (0, 0)) (0, 3)
#guard !capturedBefore capLL (fnNamed "intoCaptured") (.alloca (0, 1)) (0, 3)
#guard mayWrite capLL (fnNamed "intoCaptured") (.alloca (0, 0)) (0, 4)
#guard capturedBefore capLL (fnNamed "chain") (.alloca (0, 0)) (0, 6)
#guard capturedBefore capLL (fnNamed "chain") (.alloca (0, 1)) (0, 6)
#guard !capturedBefore capLL (fnNamed "capturedLate") (.alloca (0, 0)) (0, 3)
#guard mayWrite capLL (fnNamed "capturedLate") (.alloca (0, 0)) (0, 3)
#guard !capturedBefore capLL (fnNamed "cycle") (.alloca (0, 0)) (0, 4)
#guard !capturedBefore capLL (fnNamed "cycle") (.alloca (0, 1)) (0, 4)
#guard !capturedBefore capLL (fnNamed "mixed") (.alloca (0, 0)) (0, 6)
#guard capturedBefore capLL (fnNamed "mixed") (.alloca (0, 1)) (0, 6)

-- A definition that captures its parameter, through another definition: the fixpoint.
#guard (paramCaps capLL)[idNamed "keep"]? == some [0]
#guard (paramCaps capLL)[idNamed "wrap"]? == some [0]
#guard (paramCaps capLL)[idNamed "nokeep"]? == some []
-- Through a local alloca it captures before each call it makes and before it returns.
#guard (paramCaps capLL)[idNamed "keepVia"]? == some [0]
#guard (paramCaps capLL)[idNamed "keepViaLate"]? == some []
#guard capturedBefore capLL (fnNamed "viaDefs") (.alloca (0, 0)) (0, 4)
#guard !capturedBefore capLL (fnNamed "viaDefs") (.alloca (0, 1)) (0, 4)
#guard argReaches capLL (fnNamed "viaDefs") (.alloca (0, 0)) (0, 2)
#guard !argReaches capLL (fnNamed "viaDefs") (.alloca (0, 1)) (0, 3)

-- A call whose memory effects exclude writes writes nothing, its argument included.
#guard !mayWrite capLL (fnNamed "readOnly") (.alloca (0, 0)) (0, 1)

-- A `noalias` parameter and a `noalias` call's result are objects; a plain parameter is not.
#guard originOf? capLL (fnNamed "objects") 0 0 == some (.param 0)
#guard originOf? capLL (fnNamed "objects") 0 1 == none
#guard originOf? capLL (fnNamed "objects") 0 2 == some (.call (0, 0))

/-! ## The scope rule on a loop -/

-- `head` entered: its phi and every instruction of it, and `%e`, which reads `%b`; not `%d`.
#guard g2Levels (fnNamed "loop") 2 9 [1] == [2, 3, 4, 5, 6, 8]
#guard g2Levels (fnNamed "loop") 2 9 [] == []
#guard g2Levels (fnNamed "loop") 1 5 [1] == [2, 3, 4]
-- `entry` entered: `%n`, `%a` and what reads them, but not the phi `%i` nor what reads only it.
#guard g2Levels (fnNamed "loop") 2 9 [0] == [0, 1, 4, 6, 7, 8]

/-! ## The save point -/

#guard allocaAfter (fnNamed "vla") (0, 1)
#guard !allocaAfter (fnNamed "novla") (0, 1)
-- The block's own `alloca`, before the call, runs again through the back edge.
#guard allocaAfter (fnNamed "vlaLoop") (1, 1)

/-! ## Exemptions and additions -/

#guard volatileOnly capLL (fnNamed "vol") (.alloca (0, 0)) true
#guard !volatileOnly capLL (fnNamed "vol") (.alloca (0, 1)) true
-- A call-slot destination counts when the transfer (at `(0, 4)`) may run after the record.
#guard callSlotDest (fnNamed "slot") (.alloca (0, 1)) (0, 0)
#guard !callSlotDest (fnNamed "slot") (.alloca (0, 1)) (0, 5)
#guard !callSlotDest (fnNamed "slot") (.alloca (0, 0)) (0, 0)
#guard !callSlotDest (fnNamed "slot") (.alloca (0, 2)) (0, 0)

-- `@own` (global 1) is used by `@ownA` only; `@shared` by two functions.
#guard ownGlobals capLL (idNamed "ownA") == [1]
#guard ownGlobals capLL (idNamed "ownB") == []

/-! ## An `invoke` is the call at its block's terminator -/

#guard argReaches capLL (fnNamed "inv") (.alloca (0, 0)) (0, 1)
#guard mayWrite capLL (fnNamed "inv") (.alloca (0, 0)) (0, 1)
#guard capturedBefore capLL (fnNamed "inv") (.alloca (0, 0)) (1, 0)
#guard !capturedBefore capLL (fnNamed "inv") (.alloca (0, 0)) (0, 1)

/-! ## The objects LLVM's pipeline makes local, and the captures it cannot remove -/

ll_def cap2LL "
target datalayout = \"e-m:e-p270:32:32-p271:32:32-p272:64:64-i64:64-i128:128-f80:128-n8:16:32:64-S128\"
target triple = \"x86_64-unknown-linux-gnu\"
@gp = global ptr null
@lf = internal global i32 0
declare ptr @malloc(i64)
declare i32 @puts(ptr)
declare void @use(ptr)
declare void @g()
declare i32 @pureF(ptr) memory(read) nounwind willreturn
declare i32 @rec(ptr) returns_twice
declare ptr @llvm.stacksave.p0()
declare void @llvm.stackrestore.p0(ptr)
declare void @llvm.memset.p0.i64(ptr, i8, i64, i1)
declare i32 @__gxx_personality_v0(...)
define ptr @xmalloc(i64 %n) {
  %p = call ptr @malloc(i64 %n)
  ret ptr %p
}
define void @wrapped() {
  %p = call ptr @xmalloc(i64 4)
  store i32 0, ptr %p
  call void @g()
  ret void
}
define void @invoked() personality ptr @__gxx_personality_v0 {
entry:
  invoke ptr @xmalloc(i64 4) to label %ok unwind label %lp
ok:
  %p = phi ptr [ %0, %entry ]
  call void @g()
  ret void
lp:
  %e = landingpad { ptr, i32 } cleanup
  resume { ptr, i32 } %e
}
define void @libArg() {
  %x = alloca [8 x i8]
  %r = call i32 @puts(ptr %x)
  %s = call i32 @pureF(ptr %x)
  call void @g()
  ret void
}
define void @maybeKeep(ptr %p, i1 %c) {
entry:
  br i1 %c, label %k, label %d
k:
  store ptr %p, ptr @gp
  br label %d
d:
  ret void
}
define void @lateKeep(ptr %p) {
  call void @g()
  store ptr %p, ptr @gp
  ret void
}
define void @condCap(i1 %c) {
entry:
  %x = alloca i32
  br i1 %c, label %a, label %b
a:
  call void @use(ptr %x)
  br label %b
b:
  call void @g()
  ret void
}
define void @vset(ptr %p) {
  store volatile i32 3, ptr %p
  ret void
}
define i32 @volArg() {
  %x = alloca i32
  store volatile i32 1, ptr %x
  call void @vset(ptr %x)
  call void @llvm.memset.p0.i64(ptr %x, i8 0, i64 4, i1 true)
  %v = load volatile i32, ptr %x
  ret i32 %v
}
define i32 @volMemset() {
  %x = alloca i32
  call void @llvm.memset.p0.i64(ptr %x, i8 0, i64 4, i1 false)
  %v = load volatile i32, ptr %x
  ret i32 %v
}
define i32 @loadFirst() {
  %v = load i32, ptr @lf
  %w = add i32 %v, 1
  store i32 %w, ptr @lf
  ret i32 %v
}
define void @vscope(i64 %n) {
  %sp = call ptr @llvm.stacksave.p0()
  %v = alloca i8, i64 %n
  %r = call i32 @rec(ptr %v)
  call void @llvm.stackrestore.p0(ptr %sp)
  ret void
}
"

/-- The definition named `n` of the second test module. -/
def fn2 (n : String) : Func := (cap2LL.funcs.find? (·.name == n)).getD default

/-- The `FnId` of the definition named `n` of the second test module. -/
def id2 (n : String) : FnId := (cap2LL.funcs.findIdx? (·.name == n)).getD 0

-- An allocator wrapper's result is an object (FunctionAttrs may give it `noalias`), hidden from
-- `@g`: the shape of an allocation through `xmalloc`.
#guard originOf? cap2LL (fn2 "wrapped") 0 0 == some (.call (0, 0))
#guard !capturedBefore cap2LL (fn2 "wrapped") (.call (0, 0)) (0, 2)
-- An `invoke`'s result, passed as a phi to its normal edge (block 2, after the landing pad), is
-- an object, and so is the phi of it.
#guard (levelDefs (fn2 "invoked") 2).toList.filterMap
  (originIn cap2LL (fn2 "invoked") (objectDefs cap2LL (fn2 "invoked"))) == [.phi 2 0, .phi 2 1]

-- An argument of a C library function (`puts`) or of a call that only reads memory and returns
-- is no capture; it still lets the call write the object.
#guard !capturedBefore cap2LL (fn2 "libArg") (.alloca (0, 0)) (0, 3)
#guard mayWrite cap2LL (fn2 "libArg") (.alloca (0, 0)) (0, 3)

-- A definition captures a parameter only before any call it makes and before it returns.
#guard (paramCaps cap2LL)[id2 "maybeKeep"]? == some []
#guard (paramCaps cap2LL)[id2 "lateKeep"]? == some []
-- A capture on one branch only does not run before the call on every path.
#guard !capturedBefore cap2LL (fn2 "condCap") (.alloca (0, 0)) (2, 0)
#guard dominates (fn2 "condCap") 0 2 && !dominates (fn2 "condCap") 1 2

-- A local passed to a definition that accesses it only by volatile accesses, and written by a
-- volatile `memset`, is C's volatile object; a plain `memset` is not volatile.
#guard (volParams cap2LL)[id2 "vset"]? == some [0]
#guard volatileOnly cap2LL (fn2 "volArg") (.alloca (0, 0)) false
#guard !volatileOnly cap2LL (fn2 "volArg") (.alloca (0, 0)) true
#guard !volatileOnly cap2LL (fn2 "volMemset") (.alloca (0, 0)) false

-- An internal global read before any store keeps its initial value on entry: GlobalOpt cannot
-- make it an alloca.
#guard ownGlobals cap2LL (id2 "loadFirst") == []

-- A `stackrestore` after the record (leaving a variable-length array's scope) takes the save point.
#guard !allocaAfter (fn2 "vscope") (0, 2)
#guard saveNeeded (fn2 "vscope") (0, 2)

end LLVM2Lean.Tests.IR.Sjlj.Capture
