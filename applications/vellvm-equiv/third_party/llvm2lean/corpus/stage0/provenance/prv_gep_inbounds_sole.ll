; Provenance through integers: gep inbounds inside the sole contributing block. Ours: ret 11.
; llubi: ret 11.
target datalayout = "e-m:e-p270:32:32-p271:32:32-p272:64:64-i64:64-i128:128-f80:128-n8:16:32:64-S128"
target triple = "x86_64-unknown-linux-gnu"

define i32 @main() {
  %a = alloca [8 x i8], align 4
  %a4 = getelementptr inbounds i8, ptr %a, i64 4
  store i32 11, ptr %a4, align 4
  %xa = ptrtoint ptr %a to i64
  %r = inttoptr i64 %xa to ptr
  %g = getelementptr inbounds i8, ptr %r, i64 4
  %v = load i32, ptr %g, align 4
  ret i32 %v
}
