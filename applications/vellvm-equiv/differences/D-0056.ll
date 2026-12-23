; D-0056 (both-allowed): a load from a global declaration (no initialiser).
; Vellvm: poison. LLVM2Lean: the environment's bytes, ret 0 at the zero oracle
; (poison, as Vellvm).
;
target datalayout = "e-m:e-p270:32:32-p271:32:32-p272:64:64-i64:64-i128:128-f80:128-n8:16:32:64-S128"
target triple = "x86_64-unknown-linux-gnu"

@g = external global i32, align 4

define i32 @main() {
  %v = load i32, ptr @g, align 4
  ret i32 %v
}
