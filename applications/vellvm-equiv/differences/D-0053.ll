target datalayout = "e-m:e-p270:32:32-p271:32:32-p272:64:64-i64:64-i128:128-f80:128-n8:16:32:64-S128"
target triple = "x86_64-unknown-linux-gnu"
@a = global i8 1
@g = global {i8} { i8 5 }
define i32 @main() {
  %v = load i8, ptr @g, align 8
  %r = zext i8 %v to i32
  ret i32 %r
}
