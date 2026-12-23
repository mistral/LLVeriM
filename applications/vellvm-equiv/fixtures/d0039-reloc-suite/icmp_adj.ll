target datalayout = "e-m:e-p270:32:32-p271:32:32-p272:64:64-i64:64-i128:128-f80:128-n8:16:32:64-S128"
target triple = "x86_64-unknown-linux-gnu"

declare ptr @malloc(i64)

define i32 @main() {
  %p = call ptr @malloc(i64 8)
  %q = call ptr @malloc(i64 8)
  %e = getelementptr i8, ptr %p, i64 8
  %c = icmp eq ptr %q, %e
  %r = zext i1 %c to i32
  ret i32 %r
}
