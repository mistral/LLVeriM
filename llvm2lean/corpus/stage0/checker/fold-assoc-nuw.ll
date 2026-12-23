; LLParser folds `add nuw (add nuw (1, P), -1)`: the literal on the left swaps and the swapped
; expression is folded again, then reassociated, so the constant is P itself and main returns 1.
target datalayout = "e-m:e-p270:32:32-p271:32:32-p272:64:64-i64:64-i128:128-f80:128-n8:16:32:64-S128"
target triple = "x86_64-unknown-linux-gnu"
@g = global i32 0, align 4
define i32 @main() {
entry:
  %c = icmp eq i64 add nuw (i64 add nuw (i64 1, i64 ptrtoint (ptr @g to i64)), i64 -1), ptrtoint (ptr @g to i64)
  br i1 %c, label %yes, label %no
yes:
  ret i32 1
no:
  ret i32 2
}
