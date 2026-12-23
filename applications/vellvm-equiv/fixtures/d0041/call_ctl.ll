; D-0041 control: a plain call to @f, no access through its address: i32 0 on both sides.
target datalayout = "e-m:e-p270:32:32-p271:32:32-p272:64:64-i64:64-i128:128-f80:128-n8:16:32:64-S128"
target triple = "x86_64-unknown-linux-gnu"

define i32 @f() {
  ret i32 7
}

define i32 @main() {
  %r = call i32 @f()
  ret i32 0
}
