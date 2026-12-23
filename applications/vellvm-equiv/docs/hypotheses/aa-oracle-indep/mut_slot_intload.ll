; aa.oracle-indep mutation (A3, through memory): witness_slot.ll, but the slot is read back as
; i64 (pointer bytes loaded as an integer) and its low 4 bits returned: Vellvm 8, LLVM2Lean 0.
target datalayout = "e-m:e-p270:32:32-p271:32:32-p272:64:64-i64:64-i128:128-f80:128-n8:16:32:64-S128"
target triple = "x86_64-unknown-linux-gnu"

declare ptr @malloc(i64)
declare void @free(ptr)

define i32 @main() {
  %p = call ptr @malloc(i64 8)
  %q = call ptr @malloc(i64 8)
  %s = alloca ptr, align 8
  store ptr %q, ptr %s, align 8
  %i = load i64, ptr %s, align 8
  %m = and i64 %i, 15
  %r = trunc i64 %m to i32
  ret i32 %r
}
