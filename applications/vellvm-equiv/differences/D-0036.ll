; D-0036: an alloca of 2^63 bytes or more ((2^64 - 1) * 4 bytes): UB by LangRef c46feed:3794-3800.
; Reduced from llvm2lean corpus/stage1/upstream/alloca_size_overflow.ll; @main returns i32, so the
; result is not the void-main `none` of D-0019's cluster C9.
target datalayout = "e-m:e-p270:32:32-p271:32:32-p272:64:64-i64:64-i128:128-f80:128-n8:16:32:64-S128"
target triple = "x86_64-unknown-linux-gnu"

define i32 @main() {
  %p = alloca i32, i64 -1
  ret i32 0
}
