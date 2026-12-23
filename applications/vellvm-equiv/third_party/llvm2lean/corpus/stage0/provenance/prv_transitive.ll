; Provenance through integers: inttoptr(ptrtoint(inttoptr(ptrtoint %a)) + 4). Ours: ret 33 (the
; pointer operand of a ptrtoint contributes its resolved block). llubi: ret 33.
target datalayout = "e-m:e-p270:32:32-p271:32:32-p272:64:64-i64:64-i128:128-f80:128-n8:16:32:64-S128"
target triple = "x86_64-unknown-linux-gnu"

define i32 @main() {
  %a = alloca [2 x i32], align 4
  %a1 = getelementptr inbounds [2 x i32], ptr %a, i64 0, i64 1
  store i32 33, ptr %a1, align 4
  %xa = ptrtoint ptr %a to i64
  %r1 = inttoptr i64 %xa to ptr
  %x2 = ptrtoint ptr %r1 to i64
  %y = add i64 %x2, 4
  %r2 = inttoptr i64 %y to ptr
  %v = load i32, ptr %r2, align 4
  ret i32 %v
}
