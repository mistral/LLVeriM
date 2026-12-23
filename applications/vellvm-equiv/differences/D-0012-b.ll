; reduced from a generated F3 program (seed 2)
target datalayout = "e-m:e-p270:32:32-p271:32:32-p272:64:64-i64:64-i128:128-f80:128-n8:16:32:64-S128"

define i32 @main() {
entry:
  %p4 = alloca [16 x i8], align 16
  store i128 -12, ptr %p4
  %v5 = load i12, ptr %p4
  %v55 = zext i12 %v5 to i32
  ret i32 %v55
}
