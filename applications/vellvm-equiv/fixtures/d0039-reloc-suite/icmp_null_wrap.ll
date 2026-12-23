target datalayout = "e-m:e-p270:32:32-p271:32:32-p272:64:64-i64:64-i128:128-f80:128-n8:16:32:64-S128"
target triple = "x86_64-unknown-linux-gnu"

declare ptr @malloc(i64)

; %q is at 8 mod 16 in Vellvm (56). Two non-inbounds geps by positive offsets move it to
; Vellvm address 2^64 - relocK (in [0, 2^64)); under c + relocK, LLVM2Lean's address wraps to 0.
define i32 @main() {
  %p = call ptr @malloc(i64 8)
  %q = call ptr @malloc(i64 8)
  %g1 = getelementptr i8, ptr %q, i64 9223372036854775807
  %g2 = getelementptr i8, ptr %g1, i64 9223301650930728897
  %c = icmp eq ptr %g2, null
  %r = zext i1 %c to i32
  ret i32 %r
}
