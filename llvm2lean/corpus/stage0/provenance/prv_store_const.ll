; Provenance through integers: a store to a constant global through a round trip. Ours: UB (a
; store to a constant). llubi: UB.
target datalayout = "e-m:e-p270:32:32-p271:32:32-p272:64:64-i64:64-i128:128-f80:128-n8:16:32:64-S128"
target triple = "x86_64-unknown-linux-gnu"

@c = constant i32 5, align 4

define i32 @main() {
  %x = ptrtoint ptr @c to i64
  %r = inttoptr i64 %x to ptr
  store i32 0, ptr %r, align 4
  ret i32 0
}
