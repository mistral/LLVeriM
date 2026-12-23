; hand-written (non-vacuity): a quiet aggregate-parameter callee, so that
; FnF4RunHypNoMem.runHypF4Call_quiet discharges RunHypF4Call. No definition has an alloca, load,
; store, getelementptr, malloc, free, llvm.* or puts/putchar call; @h0's body has no call at all.

target datalayout = "e-m:e-p270:32:32-p271:32:32-p272:64:64-i64:64-i128:128-f80:128-n8:16:32:64-S128"

define [4 x i16] @h0([4 x i16] %a0) {
entry:
  %v1 = extractvalue [4 x i16] %a0, 1
  %v2 = add i16 %v1, 7
  %v3 = insertvalue [4 x i16] %a0, i16 %v2, 3
  %v4 = insertvalue [4 x i16] %v3, i16 16, 2
  ret [4 x i16] %v4
}

define i32 @main() {
entry:
  %v1 = call [4 x i16] @h0([4 x i16] [i16 2, i16 -32767, i16 3, i16 32051])
  %v2 = extractvalue [4 x i16] %v1, 0
  %o3 = zext i16 %v2 to i32
  %v4 = extractvalue [4 x i16] %v1, 3
  %o5 = zext i16 %v4 to i32
  %o6 = mul i32 %o3, 31
  %o7 = xor i32 %o6, %o5
  ret i32 %o7
}
