; D-0041-b: the store variant. Vellvm writes the function's 8-byte slot (the call still runs @f);
; LLVM2Lean gives UB "store to read-only memory" (the code block is read-only).
target datalayout = "e-m:e-p270:32:32-p271:32:32-p272:64:64-i64:64-i128:128-f80:128-n8:16:32:64-S128"
target triple = "x86_64-unknown-linux-gnu"

define i32 @f() {
  ret i32 7
}

define i32 @main() {
  store i64 0, ptr @f
  %r = call i32 @f()
  ret i32 %r
}
