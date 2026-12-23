target datalayout = "e-m:e-p270:32:32-p271:32:32-p272:64:64-i64:64-i128:128-f80:128-n8:16:32:64-S128"
target triple = "x86_64-unknown-linux-gnu"

declare ptr @malloc(i64)

define i32 @main() {
  %p = call ptr @malloc(i64 8)
  %q = call ptr @malloc(i64 16)
  store i128 7, ptr %q, align 16
  %v = load i128, ptr %q, align 16
  %r = trunc i128 %v to i32
  ret i32 %r
}
