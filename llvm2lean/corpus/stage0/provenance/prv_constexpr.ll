; Provenance through integers: the constant expression inttoptr(add(ptrtoint @g, 4)) reads @g[1].
; Ours: ret 2, the contributor @g taken from the constant tree. llubi: ret 2.
target datalayout = "e-m:e-p270:32:32-p271:32:32-p272:64:64-i64:64-i128:128-f80:128-n8:16:32:64-S128"
target triple = "x86_64-unknown-linux-gnu"

@g = global [2 x i32] [i32 1, i32 2], align 4

define i32 @main() {
  %v = load i32, ptr inttoptr (i64 add (i64 ptrtoint (ptr @g to i64), i64 4) to ptr), align 4
  ret i32 %v
}
