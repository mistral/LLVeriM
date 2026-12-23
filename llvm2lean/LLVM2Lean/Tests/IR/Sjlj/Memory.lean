import LLVM2Lean.Tests.IR.Sjlj.Run

/-!
# Non-local jumps: memory and scope at the landing

Hand-written modules for the landing's rules, each run under `semJL`: a local hidden from the jump
and written since the record becomes poison; one not written keeps its value; one captured before
the record keeps the latest value; under `optnone`, C's rule poisons a changed local even when
captured, and spares one whose every access is volatile; the scope rule poisons a phi of a block
entered again since the record. Then the objects and captures LLVM's pipeline decides: an allocator
wrapper's result, a C library function's argument, a volatile local passed by address, a call-slot
copy before the record, an internal global read before any store, a variable-length array's scope
left after the record, and TinyGo's defer frame.
-/

namespace LLVM2Lean.Tests.IR.Sjlj

open LLVM2Lean FVM LLVM2Lean.IR LLVM2Lean.IR.Sjlj

ll_def aaLL "
target datalayout = \"e-m:e-p270:32:32-p271:32:32-p272:64:64-i64:64-i128:128-f80:128-n8:16:32:64-S128\"
target triple = \"x86_64-unknown-linux-gnu\"
@g = global ptr null
declare i32 @_setjmp(ptr) returns_twice
declare void @longjmp(ptr, i32) noreturn nounwind
define void @jumper(ptr %b) {
  call void @longjmp(ptr %b, i32 1)
  unreachable
}
define i32 @poisons() {
entry:
  %b = alloca [200 x i8], align 16
  %x = alloca i32, align 4
  store i32 1, ptr %x, align 4
  %r = call i32 @_setjmp(ptr %b) returns_twice
  %z = icmp eq i32 %r, 0
  br i1 %z, label %first, label %second
first:
  store i32 2, ptr %x, align 4
  call void @jumper(ptr %b)
  unreachable
second:
  %v = load i32, ptr %x, align 4
  ret i32 %v
}
define i32 @untouched() {
entry:
  %b = alloca [200 x i8], align 16
  %x = alloca i32, align 4
  store i32 1, ptr %x, align 4
  %r = call i32 @_setjmp(ptr %b) returns_twice
  %z = icmp eq i32 %r, 0
  br i1 %z, label %first, label %second
first:
  call void @jumper(ptr %b)
  unreachable
second:
  %v = load i32, ptr %x, align 4
  ret i32 %v
}
define i32 @keeps() {
entry:
  %b = alloca [200 x i8], align 16
  %x = alloca i32, align 4
  store ptr %x, ptr @g, align 8
  store i32 1, ptr %x, align 4
  %r = call i32 @_setjmp(ptr %b) returns_twice
  %z = icmp eq i32 %r, 0
  br i1 %z, label %first, label %second
first:
  store i32 2, ptr %x, align 4
  call void @jumper(ptr %b)
  unreachable
second:
  %v = load i32, ptr %x, align 4
  ret i32 %v
}
define i32 @crule() noinline optnone {
entry:
  %b = alloca [200 x i8], align 16
  %x = alloca i32, align 4
  store ptr %x, ptr @g, align 8
  store i32 1, ptr %x, align 4
  %r = call i32 @_setjmp(ptr %b) returns_twice
  %z = icmp eq i32 %r, 0
  br i1 %z, label %first, label %second
first:
  store i32 2, ptr %x, align 4
  call void @jumper(ptr %b)
  unreachable
second:
  %v = load i32, ptr %x, align 4
  ret i32 %v
}
define i32 @volatile() noinline optnone {
entry:
  %b = alloca [200 x i8], align 16
  %x = alloca i32, align 4
  store volatile i32 1, ptr %x, align 4
  %r = call i32 @_setjmp(ptr %b) returns_twice
  %z = icmp eq i32 %r, 0
  br i1 %z, label %first, label %second
first:
  store volatile i32 2, ptr %x, align 4
  call void @jumper(ptr %b)
  unreachable
second:
  %v = load volatile i32, ptr %x, align 4
  ret i32 %v
}
define i32 @scope() {
entry:
  %b = alloca [200 x i8], align 16
  %c = alloca i32, align 4
  store i32 0, ptr %c, align 4
  br label %A
A:
  %i = phi i32 [ 0, %entry ], [ 1, %B ]
  %k = load i32, ptr %c, align 4
  %t = icmp eq i32 %k, 1
  br i1 %t, label %J, label %S
S:
  %r = call i32 @_setjmp(ptr %b) returns_twice
  %z = icmp eq i32 %r, 0
  br i1 %z, label %B, label %done
B:
  store i32 1, ptr %c, align 4
  br label %A
J:
  call void @jumper(ptr %b)
  unreachable
done:
  ret i32 %i
}
"

-- J-AA: `%x` is hidden (captured nowhere) and written since the record: poison at the landing.
#guard resJ aaLL "poisons" == "poison"
-- Not written since the record: it keeps its value.
#guard resJ aaLL "untouched" == "1"
-- Captured before the record (stored to a global): the jump may access it, it keeps the latest value.
#guard resJ aaLL "keeps" == "2"
-- Under `optnone`, C's rule: a local changed since the record is indeterminate, captured or not.
#guard resJ aaLL "crule" == "poison"
-- C's volatile-qualified object keeps its contents.
#guard resJ aaLL "volatile" == "2"
-- The scope rule: `%i`, a phi of a block entered again since the record, is poison at the landing.
#guard resJ aaLL "scope" == "poison"

/-! ## The objects, captures and exemptions LLVM's pipeline decides -/

ll_def objLL "
target datalayout = \"e-m:e-p270:32:32-p271:32:32-p272:64:64-i64:64-i128:128-f80:128-n8:16:32:64-S128\"
target triple = \"x86_64-unknown-linux-gnu\"
@cnt = internal global i32 0
declare ptr @malloc(i64)
declare i32 @puts(ptr)
declare i32 @_setjmp(ptr) returns_twice
declare void @longjmp(ptr, i32) noreturn nounwind
declare ptr @llvm.stacksave.p0()
declare void @llvm.stackrestore.p0(ptr)
declare void @llvm.memcpy.p0.p0.i64(ptr, ptr, i64, i1)
define void @jumper(ptr %b) {
  call void @longjmp(ptr %b, i32 1)
  unreachable
}
define ptr @xmalloc(i64 %n) {
  %p = call ptr @malloc(i64 %n)
  ret ptr %p
}
define i32 @wrapper() {
entry:
  %b = alloca [200 x i8], align 16
  %p = call ptr @xmalloc(i64 4)
  store i32 0, ptr %p, align 4
  %r = call i32 @_setjmp(ptr %b) returns_twice
  %z = icmp eq i32 %r, 0
  br i1 %z, label %first, label %second
first:
  store i32 1, ptr %p, align 4
  call void @jumper(ptr %b)
  unreachable
second:
  %v = load i32, ptr %p, align 4
  ret i32 %v
}
define i32 @libarg() {
entry:
  %b = alloca [200 x i8], align 16
  %p = call ptr @malloc(i64 16)
  store i8 97, ptr %p, align 1
  %p1 = getelementptr i8, ptr %p, i64 1
  store i8 0, ptr %p1, align 1
  %u = call i32 @puts(ptr %p)
  %r = call i32 @_setjmp(ptr %b) returns_twice
  %z = icmp eq i32 %r, 0
  br i1 %z, label %first, label %second
first:
  store i8 120, ptr %p, align 1
  call void @jumper(ptr %b)
  unreachable
second:
  %v = load i8, ptr %p, align 1
  %w = zext i8 %v to i32
  ret i32 %w
}
define void @vset(ptr %p, i32 %v) {
  store volatile i32 %v, ptr %p, align 4
  ret void
}
define i32 @volarg() noinline optnone {
entry:
  %b = alloca [200 x i8], align 16
  %x = alloca i32, align 4
  store volatile i32 1, ptr %x, align 4
  %r = call i32 @_setjmp(ptr %b) returns_twice
  %z = icmp eq i32 %r, 0
  br i1 %z, label %first, label %second
first:
  call void @vset(ptr %x, i32 2)
  call void @jumper(ptr %b)
  unreachable
second:
  %v = load volatile i32, ptr %x, align 4
  ret i32 %v
}
define void @h(ptr %t) {
  store i32 5, ptr %t, align 4
  ret void
}
define i32 @slotbefore() {
entry:
  %b = alloca [200 x i8], align 16
  %tmp = alloca i32, align 4
  %dst = alloca i32, align 4
  call void @h(ptr %tmp)
  call void @llvm.memcpy.p0.p0.i64(ptr %dst, ptr %tmp, i64 4, i1 false)
  %r = call i32 @_setjmp(ptr %b) returns_twice
  %z = icmp eq i32 %r, 0
  br i1 %z, label %first, label %second
first:
  call void @jumper(ptr %b)
  unreachable
second:
  %v = load i32, ptr %dst, align 4
  ret i32 %v
}
define i32 @loadfirst() {
entry:
  %b = alloca [200 x i8], align 16
  %r = call i32 @_setjmp(ptr %b) returns_twice
  %k = load i32, ptr @cnt, align 4
  %k1 = add i32 %k, 1
  store i32 %k1, ptr @cnt, align 4
  %z = icmp eq i32 %r, 0
  br i1 %z, label %first, label %second
first:
  call void @jumper(ptr %b)
  unreachable
second:
  ret i32 %k1
}
define i32 @vlascope() {
entry:
  %b = alloca [200 x i8], align 16
  %sp = call ptr @llvm.stacksave.p0()
  %v = alloca i8, i64 8, align 1
  store i8 1, ptr %v, align 1
  %r = call i32 @_setjmp(ptr %b) returns_twice
  call void @llvm.stackrestore.p0(ptr %sp)
  %z = icmp eq i32 %r, 0
  br i1 %z, label %first, label %second
first:
  call void @jumper(ptr %b)
  unreachable
second:
  ret i32 3
}
"

-- An allocator wrapper's result is an object (FunctionAttrs may give `xmalloc` a `noalias`
-- result, and inlining makes the allocation the function's own): hidden and written, poison.
#guard resJ objLL "wrapper" == "poison"
-- `puts` captures nothing for LLVM (InferFunctionAttrs): the block stays hidden, its written byte
-- is poison.
#guard resJ objLL "libarg" == "poison"
-- Under `optnone`, a local passed to a definition that only accesses it by volatile accesses is
-- C's volatile object: it keeps its value.
#guard resJ objLL "volarg" == "2"
-- A call-slot copy made before the record poisons nothing.
#guard resJ objLL "slotbefore" == "5"
-- An internal global read before any store is no alloca for GlobalOpt: it keeps its latest value.
#guard resJ objLL "loadfirst" == "2"
-- A `stackrestore` that leaves a variable-length array's scope after the record ends the save
-- point: the landing's restore is `unsupported` (C17 7.13.2.1p2 makes the jump undefined).
#guard resJ objLL "vlascope" == "unsupported"

/-- TinyGo's twin `corpus/tinygo/tinygo_defer.ll`: a panic two frames down lands at its deferring
function, whose defer frame is an argument of the recognised assembly (a capture for LLVM). -/
def deferSrc : String := include_str "../../../../corpus/tinygo/tinygo_defer.ll"

-- The defer frame keeps the panic's fields; `main` returns 0.
#guard (match elabLL deferSrc with | .ok m => resJ m | .error _ => "elab") == "0"

end LLVM2Lean.Tests.IR.Sjlj
