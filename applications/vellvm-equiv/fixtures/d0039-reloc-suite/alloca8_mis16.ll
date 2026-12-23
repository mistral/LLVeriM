target datalayout = "e-m:e-p270:32:32-p271:32:32-p272:64:64-i64:64-i128:128-f80:128-n8:16:32:64-S128"
target triple = "x86_64-unknown-linux-gnu"

define i32 @main() {
  %a = alloca [8 x i8], align 16
  %b = alloca i64, align 8
  store i64 7, ptr %b, align 8
  %i = ptrtoint ptr %b to i64
  %m = and i64 %i, 15
  %r = trunc i64 %m to i32
  ret i32 %r
}
