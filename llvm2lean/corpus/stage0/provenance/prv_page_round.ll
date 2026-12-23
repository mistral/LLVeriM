; Provenance through integers: rounding a heap pointer up to a page, (ptrtoint %p + 4095) & -4096,
; inside an 8 KiB block. Ours: ret 5. llubi: ret 5.
target datalayout = "e-m:e-p270:32:32-p271:32:32-p272:64:64-i64:64-i128:128-f80:128-n8:16:32:64-S128"
target triple = "x86_64-unknown-linux-gnu"

define i32 @main() {
  %p = call ptr @malloc(i64 8192)
  %x = ptrtoint ptr %p to i64
  %y = add i64 %x, 4095
  %z = and i64 %y, -4096
  %r = inttoptr i64 %z to ptr
  store i32 5, ptr %r, align 4
  %v = load i32, ptr %r, align 4
  call void @free(ptr %p)
  ret i32 %v
}
declare ptr @malloc(i64)
declare void @free(ptr)
