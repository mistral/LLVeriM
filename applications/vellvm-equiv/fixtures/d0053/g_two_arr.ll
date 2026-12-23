target datalayout = "e-m:e-p270:32:32-p271:32:32-p272:64:64-i64:64-i128:128-f80:128-n8:16:32:64-S128"
target triple = "x86_64-unknown-linux-gnu"
@a = global i8 1
@g = global [32 x i8] zeroinitializer
define i32 @main() {
  store i8 5, ptr @g, align 1
  %v = load i32, ptr @g, align 4
  ret i32 %v
}
