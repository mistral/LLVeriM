; Provenance through integers: a round-tripped pointer passed as a dereferenceable(4) argument.
; Ours: ret 37. llubi: ret 37.
target datalayout = "e-m:e-p270:32:32-p271:32:32-p272:64:64-i64:64-i128:128-f80:128-n8:16:32:64-S128"
target triple = "x86_64-unknown-linux-gnu"

define i32 @f(ptr dereferenceable(4) %p) {
  %v = load i32, ptr %p, align 4
  ret i32 %v
}
define i32 @main() {
  %a = alloca i32, align 4
  store i32 37, ptr %a, align 4
  %xa = ptrtoint ptr %a to i64
  %r = inttoptr i64 %xa to ptr
  %v = call i32 @f(ptr dereferenceable(4) %r)
  ret i32 %v
}
