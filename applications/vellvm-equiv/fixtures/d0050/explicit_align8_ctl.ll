target datalayout = "e-m:e-p270:32:32-p271:32:32-p272:64:64-i64:64-i128:128-f80:128-n8:16:32:64-S128"
target triple = "x86_64-unknown-linux-gnu"
define i32 @main() {
  %p = alloca {i8}, align 8
  store i8 5, ptr %p, align 1
  %v = load i8, ptr %p, align 8
  %r = zext i8 %v to i32
  ret i32 %r
}
