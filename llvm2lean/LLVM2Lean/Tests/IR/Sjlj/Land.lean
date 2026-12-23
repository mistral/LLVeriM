import LLVM2Lean.Tests.IR.Sjlj.Run

/-!
# Non-local jumps: runs

Hand-written modules, each run under `semJL`: the round trip (`setjmp` returns 0, then the jump's
value), a value of 0 read as 1, a jump through a buffer whose recording activation has returned, a
buffer overwritten since its record, and the call forms `siteOK` refuses.
-/

namespace LLVM2Lean.Tests.IR.Sjlj

open LLVM2Lean FVM LLVM2Lean.IR LLVM2Lean.IR.Sjlj

/-! ## The round trip -/

ll_def rtLL "
target datalayout = \"e-m:e-p270:32:32-p271:32:32-p272:64:64-i64:64-i128:128-f80:128-n8:16:32:64-S128\"
target triple = \"x86_64-unknown-linux-gnu\"
@n = global i32 0
declare i32 @_setjmp(ptr) returns_twice
declare void @longjmp(ptr, i32) noreturn nounwind
define void @jumper(ptr %b, i32 %v) {
  call void @longjmp(ptr %b, i32 %v)
  unreachable
}
define i32 @main() {
entry:
  %b = alloca [200 x i8]
  %r = call i32 @_setjmp(ptr %b) returns_twice
  %z = icmp eq i32 %r, 0
  br i1 %z, label %first, label %second
first:
  call void @jumper(ptr %b, i32 7)
  unreachable
second:
  ret i32 %r
}
define i32 @zero() {
entry:
  %b = alloca [200 x i8]
  %r = call i32 @_setjmp(ptr %b) returns_twice
  %z = icmp eq i32 %r, 0
  br i1 %z, label %first, label %second
first:
  call void @jumper(ptr %b, i32 0)
  unreachable
second:
  ret i32 %r
}
define i32 @twice() {
entry:
  %b = alloca [200 x i8], align 16
  %r = call i32 @_setjmp(ptr %b) returns_twice
  %k = load i32, ptr @n, align 4
  %k1 = add i32 %k, 1
  store i32 %k1, ptr @n, align 4
  %done = icmp eq i32 %k1, 3
  br i1 %done, label %out, label %again
again:
  call void @jumper(ptr %b, i32 %k1)
  unreachable
out:
  ret i32 %r
}
"

-- The jump passes `jumper`'s frame and lands at `main`'s record with its value.
#guard resJ rtLL == "7"
-- A value of 0 lands as 1 (C17 7.13.2.1p4).
#guard resJ rtLL "zero" == "1"
-- The record holds after a landing: a second jump through the same buffer lands again.
#guard resJ rtLL "twice" == "2"

/-! ## Stale and changed buffers -/

ll_def staleLL "
target datalayout = \"e-m:e-p270:32:32-p271:32:32-p272:64:64-i64:64-i128:128-f80:128-n8:16:32:64-S128\"
target triple = \"x86_64-unknown-linux-gnu\"
declare i32 @_setjmp(ptr) returns_twice
declare void @longjmp(ptr, i32) noreturn nounwind
define void @rec(ptr %b) {
  %r = call i32 @_setjmp(ptr %b) returns_twice
  ret void
}
define i32 @main() {
  %b = alloca [200 x i8]
  call void @rec(ptr %b)
  call void @longjmp(ptr %b, i32 1)
  unreachable
}
define i32 @changed() {
entry:
  %b = alloca [200 x i8], align 16
  %r = call i32 @_setjmp(ptr %b) returns_twice
  %z = icmp eq i32 %r, 0
  br i1 %z, label %first, label %second
first:
  store i64 1, ptr %b, align 8
  call void @longjmp(ptr %b, i32 1)
  unreachable
second:
  ret i32 %r
}
define i32 @short() {
  %b = alloca [64 x i8]
  %r = call i32 @_setjmp(ptr %b) returns_twice
  ret i32 %r
}
"

-- The recording activation returned: no live frame holds the record, the start frame makes it UB.
#guard resJ staleLL == "ub"
-- The buffer was written after its record: UB at the landing.
#guard resJ staleLL "changed" == "ub"
#guard (whyJ staleLL).startsWith "longjmp: no live activation holds a record"
#guard whyJ staleLL "changed" == "longjmp: the jmp_buf changed since its setjmp (C17 7.13.2.1p2)"
-- A buffer shorter than the register area: UB at the record.
#guard resJ staleLL "short" == "ub"
#guard whyJ staleLL "short" == "out-of-bounds access"

/-! ## Where a primitive takes effect -/

ll_def siteLL "
target datalayout = \"e-m:e-p270:32:32-p271:32:32-p272:64:64-i64:64-i128:128-f80:128-n8:16:32:64-S128\"
target triple = \"x86_64-unknown-linux-gnu\"
declare i32 @_setjmp(ptr) returns_twice
declare i32 @setjmp(ptr)
declare void @longjmp(ptr, i32) noreturn nounwind
define i32 @tailcall() {
  %b = alloca [200 x i8]
  %r = tail call i32 @_setjmp(ptr %b) returns_twice
  ret i32 %r
}
define i32 @noattr() {
  %b = alloca [200 x i8]
  %r = call i32 @setjmp(ptr %b)
  ret i32 %r
}
define i32 @wr() {
entry:
  %b = alloca [200 x i8]
  %r = call i32 @_setjmp(ptr %b) returns_twice
  %z = icmp eq i32 %r, 0
  br i1 %z, label %first, label %second
first:
  call void @jumpwr(ptr %b) nounwind willreturn
  unreachable
second:
  ret i32 %r
}
define void @jumpwr(ptr %b) {
  call void @longjmp(ptr %b, i32 1)
  unreachable
}
"

-- A `tail` setjmp and one declared without `returns_twice` get no second return: `unsupported`.
#guard resJ siteLL "tailcall" == "unsupported"
#guard resJ siteLL "noattr" == "unsupported"
-- Leaving a `nounwind willreturn` call by a jump is UB.
#guard resJ siteLL "wr" == "ub"

end LLVM2Lean.Tests.IR.Sjlj
