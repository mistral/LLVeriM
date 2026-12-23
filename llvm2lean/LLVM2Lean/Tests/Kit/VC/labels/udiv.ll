target datalayout = "e-m:e-p270:32:32-p271:32:32-p272:64:64-i64:64-i128:128-f80:128-n8:16:32:64-S128"
target triple = "x86_64-unknown-linux-gnu"

define i32 @f(i32 %n, i32 %d) {
entry:
  %c = icmp eq i32 %d, 0
  br i1 %c, label %return, label %0

0:
  %q = udiv i32 %n, %d
  %m = add i32 %q, -1
  br label %return

return:
  %r = phi i32 [ 0, %entry ], [ %m, %0 ]
  ret i32 %r
}
