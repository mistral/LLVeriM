; Provenance through integers: an access at the end of the contributing block (outside it). Ours:
; unsupported (the access starts outside the resolved block). llubi: UB (out of bounds).
target datalayout = "e-m:e-p270:32:32-p271:32:32-p272:64:64-i64:64-i128:128-f80:128-n8:16:32:64-S128"
target triple = "x86_64-unknown-linux-gnu"

define i32 @main() {
  %a = alloca i32, align 4
  %b = alloca i32, align 4
  store i32 1, ptr %b, align 4
  %xa = ptrtoint ptr %a to i64
  %y = add i64 %xa, 4
  %r = inttoptr i64 %y to ptr
  store i32 0, ptr %r, align 4
  ret i32 0
}
