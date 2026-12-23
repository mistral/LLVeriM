; Provenance through integers: std::align's idiom, inttoptr((ptrtoint %buf + 15) & -16), then an
; `align 16` access on an `align 1` buffer. Ours: ret 42, alignment judged on the run's
; address, which the rounding aligns (not on the block's alignment). llubi: ret 42.
target datalayout = "e-m:e-p270:32:32-p271:32:32-p272:64:64-i64:64-i128:128-f80:128-n8:16:32:64-S128"
target triple = "x86_64-unknown-linux-gnu"

define i32 @main() {
  %buf = alloca [32 x i8], align 1
  %x = ptrtoint ptr %buf to i64
  %y = add i64 %x, 15
  %z = and i64 %y, -16
  %r = inttoptr i64 %z to ptr
  store i64 42, ptr %r, align 16
  %v = load i64, ptr %r, align 16
  %w = trunc i64 %v to i32
  ret i32 %w
}
