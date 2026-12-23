target datalayout = "e-m:e-p270:32:32-p271:32:32-p272:64:64-i64:64-i128:128-f80:128-n8:16:32:64-S128"
target triple = "x86_64-unknown-linux-gnu"

declare ptr @malloc(i64)

define i32 @main() {
  %p = call ptr @malloc(i64 8)
  %q = call ptr @malloc(i64 8)
  %c1 = icmp eq ptr %q, %q
  %c2 = icmp ule ptr %q, %q
  %z1 = zext i1 %c1 to i32
  %z2 = zext i1 %c2 to i32
  %s = shl i32 %z2, 1
  %r = or i32 %z1, %s
  ret i32 %r
}
