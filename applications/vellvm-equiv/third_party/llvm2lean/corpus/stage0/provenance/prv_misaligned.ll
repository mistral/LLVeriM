; Provenance through integers: a misaligned access through a round trip, UB on the address alone.
; Ours: UB (misaligned). llubi: UB (misaligned).
target datalayout = "e-m:e-p270:32:32-p271:32:32-p272:64:64-i64:64-i128:128-f80:128-n8:16:32:64-S128"
target triple = "x86_64-unknown-linux-gnu"

define i32 @main() {
  %a = alloca i64, align 8
  %xa = ptrtoint ptr %a to i64
  %y = add i64 %xa, 1
  %r = inttoptr i64 %y to ptr
  %v = load i32, ptr %r, align 4
  ret i32 %v
}
