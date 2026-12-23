; Provenance through integers: an access that starts inside the resolved block and runs past its
; end is UB in both readings. Ours: UB (out of bounds). llubi: UB (out of bounds).
target datalayout = "e-m:e-p270:32:32-p271:32:32-p272:64:64-i64:64-i128:128-f80:128-n8:16:32:64-S128"
target triple = "x86_64-unknown-linux-gnu"

define i32 @main() {
  %a = alloca [4 x i8], align 8
  %xa = ptrtoint ptr %a to i64
  %r = inttoptr i64 %xa to ptr
  store i64 0, ptr %r, align 8
  ret i32 0
}
