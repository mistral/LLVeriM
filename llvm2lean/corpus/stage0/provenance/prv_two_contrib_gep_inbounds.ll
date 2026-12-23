; Provenance through integers: gep inbounds off a pointer with two contributing blocks. Ours:
; unsupported (gep inbounds is judged only with a sole contributor). llubi: ret 11.
target datalayout = "e-m:e-p270:32:32-p271:32:32-p272:64:64-i64:64-i128:128-f80:128-n8:16:32:64-S128"
target triple = "x86_64-unknown-linux-gnu"

define i32 @main() {
  %a = alloca [8 x i8], align 4
  %b = alloca i32, align 4
  %a4 = getelementptr inbounds i8, ptr %a, i64 4
  store i32 11, ptr %a4, align 4
  %xa = ptrtoint ptr %a to i64
  %xb = ptrtoint ptr %b to i64
  %d = sub i64 %xb, %xb
  %y = add i64 %xa, %d
  %r = inttoptr i64 %y to ptr
  %g = getelementptr inbounds i8, ptr %r, i64 4
  %v = load i32, ptr %g, align 4
  ret i32 %v
}
