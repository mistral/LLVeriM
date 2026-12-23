; Provenance through integers: gep inbounds from strictly inside the sole contributing block to
; outside it is poison in both readings (no other block holds an address strictly inside
; %a); the store through it is UB. Ours: UB. llubi: UB (a poison pointer).
target datalayout = "e-m:e-p270:32:32-p271:32:32-p272:64:64-i64:64-i128:128-f80:128-n8:16:32:64-S128"
target triple = "x86_64-unknown-linux-gnu"

define i32 @main() {
  %a = alloca [8 x i8], align 4
  %xa = ptrtoint ptr %a to i64
  %y = add i64 %xa, 2
  %r = inttoptr i64 %y to ptr
  %g = getelementptr inbounds i8, ptr %r, i64 16
  store i8 0, ptr %g, align 1
  ret i32 0
}
