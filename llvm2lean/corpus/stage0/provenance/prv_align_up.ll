; Provenance through integers: align-up rounding of a heap pointer, (ptrtoint %p + 8) & -8, then an
; aligned i64 access inside the block. Ours: ret 9. llubi: ret 9.
target datalayout = "e-m:e-p270:32:32-p271:32:32-p272:64:64-i64:64-i128:128-f80:128-n8:16:32:64-S128"
target triple = "x86_64-unknown-linux-gnu"

define i32 @main() {
  %p = call ptr @malloc(i64 16)
  %x = ptrtoint ptr %p to i64
  %x1 = add i64 %x, 1
  %y = add i64 %x1, 7
  %z = and i64 %y, -8
  %r = inttoptr i64 %z to ptr
  store i64 9, ptr %r, align 8
  %v = load i64, ptr %r, align 8
  %w = trunc i64 %v to i32
  call void @free(ptr %p)
  ret i32 %w
}
declare ptr @malloc(i64)
declare void @free(ptr)
