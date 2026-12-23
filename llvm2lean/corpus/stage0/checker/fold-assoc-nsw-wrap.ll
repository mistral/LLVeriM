; `add nsw (add nsw (P, INT64_MAX), 1)` is `add (P, INT64_MIN)` in LLVM's module (reassociated, no
; flags), equal to the right-hand side, so main returns 1.
target datalayout = "e-m:e-p270:32:32-p271:32:32-p272:64:64-i64:64-i128:128-f80:128-n8:16:32:64-S128"
target triple = "x86_64-unknown-linux-gnu"
@g = global i32 0, align 4
define i32 @main() {
entry:
  %c = icmp eq i64 add nsw (i64 add nsw (i64 ptrtoint (ptr @g to i64), i64 9223372036854775807), i64 1), add (i64 ptrtoint (ptr @g to i64), i64 -9223372036854775808)
  br i1 %c, label %yes, label %no
yes:
  ret i32 1
no:
  ret i32 2
}
