target datalayout = "e-m:e-p270:32:32-p271:32:32-p272:64:64-i64:64-i128:128-f80:128-n8:16:32:64-S128"
target triple = "x86_64-unknown-linux-gnu"

declare ptr @malloc(i64)

define i32 @main() {
  %a = alloca [9 x i8], align 1
  %m = call ptr @malloc(i64 8)
  %b = alloca i8, align 1
  %ia = ptrtoint ptr %a to i64
  %ib = ptrtoint ptr %b to i64
  %d = sub i64 %ib, %ia
  %r = trunc i64 %d to i32
  ret i32 %r
}
