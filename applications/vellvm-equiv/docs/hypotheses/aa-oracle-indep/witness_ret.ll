; aa.oracle-indep positive witness (ret): two malloc(8); Vellvm puts the second at 8 mod 16
; (heap arm of BadPlace fails), LLVM2Lean 16-aligned. No address reaches an integer, a pointer
; compare or an address-reading gep: the observation is layout-free. Expect 42 on both sides.
target datalayout = "e-m:e-p270:32:32-p271:32:32-p272:64:64-i64:64-i128:128-f80:128-n8:16:32:64-S128"
target triple = "x86_64-unknown-linux-gnu"

declare ptr @malloc(i64)
declare void @free(ptr)

define i32 @main() {
  %p = call ptr @malloc(i64 8)
  %q = call ptr @malloc(i64 8)
  store i32 40, ptr %p, align 4
  store i32 2, ptr %q, align 4
  %a = load i32, ptr %p, align 4
  %b = load i32, ptr %q, align 4
  %s = add i32 %a, %b
  call void @free(ptr %q)
  call void @free(ptr %p)
  ret i32 %s
}
