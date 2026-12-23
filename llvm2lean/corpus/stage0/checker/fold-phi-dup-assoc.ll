; Two phi entries for one predecessor that LLParser folds to the same constant: `(P + 1) + 2` is
; reassociated to `P + 3`, the other entry. llvm-as accepts the module and main returns 0.
target datalayout = "e-m:e-p270:32:32-p271:32:32-p272:64:64-i64:64-i128:128-f80:128-n8:16:32:64-S128"
target triple = "x86_64-unknown-linux-gnu"
@g = global [4 x i32] zeroinitializer
@al = alias [4 x i32], ptr @g
define i32 @main() {
entry:
  %x = add i32 0, 0
  switch i32 %x, label %b [ i32 1, label %b ]
b:
  %p = phi i32 [ add (i32 add (i32 ptrtoint (ptr @g to i32), i32 1), i32 2), %entry ], [ add (i32 ptrtoint (ptr @g to i32), i32 3), %entry ]
  ret i32 0
}
