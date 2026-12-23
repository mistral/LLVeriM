target datalayout = "e-m:e-p270:32:32-p271:32:32-p272:64:64-i64:64-i128:128-f80:128-n8:16:32:64-S128"
target triple = "x86_64-unknown-linux-gnu"

declare ptr @malloc(i64)

define i32 @main() {
  %a = alloca [9 x i8], align 1
  %m = call ptr @malloc(i64 16)
  %b = alloca i64, align 8
  %x = ptrtoint ptr %b to i64
  %s = lshr exact i64 %x, 4
  %t = shl i64 %s, 4
  %c = icmp eq i64 %t, %x
  br i1 %c, label %yes, label %no

yes:
  ret i32 1

no:
  ret i32 2
}
