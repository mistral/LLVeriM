; Provenance through integers: inttoptr(ptrtoint %a + 8) reads %a[2]; both readings define it.
; Ours: ret 7, the access resolved through the contributor %a. llubi: ret 7.
target datalayout = "e-m:e-p270:32:32-p271:32:32-p272:64:64-i64:64-i128:128-f80:128-n8:16:32:64-S128"
target triple = "x86_64-unknown-linux-gnu"

define i32 @main() {
  %a = alloca [4 x i32], align 4
  %e2 = getelementptr inbounds [4 x i32], ptr %a, i64 0, i64 2
  store i32 7, ptr %e2, align 4
  %x = ptrtoint ptr %a to i64
  %y = add i64 %x, 8
  %r = inttoptr i64 %y to ptr
  %v = load i32, ptr %r, align 4
  ret i32 %v
}
