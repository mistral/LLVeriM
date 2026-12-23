target datalayout = "e-m:e-p270:32:32-p271:32:32-p272:64:64-i64:64-i128:128-f80:128-n8:16:32:64-S128"
target triple = "x86_64-unknown-linux-gnu"
@s = global [2 x i8] c"A\00"
declare i32 @puts(ptr)
define i32 @main() {
  store i8 poison, ptr @s, align 1
  %r = call i32 @puts(ptr @s)
  ret i32 0
}
