; aa.oracle-indep rule 6 for LoadLinkHead: mut_slot_intload.ll
; with both heap pointers read back as i64 through one slot, so that one load reads each block.
target datalayout = "e-m:e-p270:32:32-p271:32:32-p272:64:64-i64:64-i128:128-f80:128-n8:16:32:64-S128"
target triple = "x86_64-unknown-linux-gnu"

declare ptr @malloc(i64)
declare void @free(ptr)

define i32 @main() {
  %p = call ptr @malloc(i64 8)
  %q = call ptr @malloc(i64 8)
  %s = alloca ptr, align 8
  store ptr %p, ptr %s, align 8
  %i = load i64, ptr %s, align 8
  store ptr %q, ptr %s, align 8
  %j = load i64, ptr %s, align 8
  %m = xor i64 %i, %j
  %n = and i64 %m, 15
  %r = trunc i64 %n to i32
  ret i32 %r
}
