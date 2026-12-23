target datalayout = "e-m:e-p270:32:32-p271:32:32-p272:64:64-i64:64-i128:128-f80:128-n8:16:32:64-S128"
target triple = "x86_64-unknown-linux-gnu"
declare ptr @malloc(i64)
define i32 @main() {
  %p = call ptr @malloc(i64 4)
  %n = icmp eq ptr %p, null
  %r = zext i1 %n to i32
  ret i32 %r
}
