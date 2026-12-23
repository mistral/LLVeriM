; D-0041: a load through a function's address. Vellvm gives every function an 8-byte slot, so the
; load is defined; LLVM2Lean's code block is zero bytes long, so the load is out of bounds (UB).
; LangRef c46feed:3838-3857 associates no address range with a function's address.
target datalayout = "e-m:e-p270:32:32-p271:32:32-p272:64:64-i64:64-i128:128-f80:128-n8:16:32:64-S128"
target triple = "x86_64-unknown-linux-gnu"

define i32 @f() {
  ret i32 7
}

define i32 @main() {
  %b = load i8, ptr @f
  ret i32 0
}
