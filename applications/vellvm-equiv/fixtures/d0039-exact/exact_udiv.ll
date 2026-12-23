target datalayout = "e-m:e-p270:32:32-p271:32:32-p272:64:64-i64:64-i128:128-f80:128-n8:16:32:64-S128"
target triple = "x86_64-unknown-linux-gnu"

declare ptr @malloc(i64)

define i32 @main() {
  %p = call ptr @malloc(i64 8)
  %q = call ptr @malloc(i64 8)
  %a = ptrtoint ptr %q to i64
  %s = udiv exact i64 %a, 16
  %t = shl i64 %s, 4
  %c = icmp eq i64 %t, %a
  br i1 %c, label %yes, label %no

yes:
  ret i32 1

no:
  ret i32 2
}
