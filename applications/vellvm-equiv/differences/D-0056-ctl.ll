; D-0056 control: the same load from a defined global with a zero initialiser. Vellvm and
; LLVM2Lean: ret 0.
target datalayout = "e-m:e-p270:32:32-p271:32:32-p272:64:64-i64:64-i128:128-f80:128-n8:16:32:64-S128"
target triple = "x86_64-unknown-linux-gnu"

@g = global i32 0, align 4

define i32 @main() {
  %v = load i32, ptr @g, align 4
  ret i32 %v
}
