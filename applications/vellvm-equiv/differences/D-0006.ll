target datalayout = "e-m:e-p270:32:32-p271:32:32-p272:64:64-i64:64-i128:128-f80:128-n8:16:32:64-S128"
target triple = "x86_64-unknown-linux-gnu"

define i32 @main(i32 %argc, ptr %argv) {
  %g = getelementptr {i8, i128}, ptr null, i64 0, i32 1
  %x = ptrtoint ptr %g to i64
  %r = trunc i64 %x to i32
  ret i32 %r
}
