; D-0048 in count form: alloca of 2^47 elements of i8 (the bytes of D-0048.ll's [2^47 x i8]),
; as D-0036 does. It is the program of the formal witness Equiv.Differences.D0048.not_E1:
; Vellvm's memory is unbounded, so the alloca succeeds and @main returns 0; LLVM2Lean is oom.
target datalayout = "e-m:e-p270:32:32-p271:32:32-p272:64:64-i64:64-i128:128-f80:128-n8:16:32:64-S128"
target triple = "x86_64-unknown-linux-gnu"

define i32 @main() {
  %p = alloca i8, i64 140737488355328
  ret i32 0
}
