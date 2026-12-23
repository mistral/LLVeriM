; On i1, `sub nuw (X, true)` is `xor (X, true)` in LLVM's module (no flags), so main returns 1.
target datalayout = "e-m:e-p270:32:32-p271:32:32-p272:64:64-i64:64-i128:128-f80:128-n8:16:32:64-S128"
target triple = "x86_64-unknown-linux-gnu"
@g = global i32 0, align 4
define i32 @main() {
entry:
  %c = icmp eq i1 sub nuw (i1 ptrtoint (ptr @g to i1), i1 true), true
  br i1 %c, label %yes, label %no
yes:
  ret i32 1
no:
  ret i32 2
}
