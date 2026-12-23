; Provenance through integers: a round-tripped pointer passed byval. Ours: ret 39. llubi: ret 39.
target datalayout = "e-m:e-p270:32:32-p271:32:32-p272:64:64-i64:64-i128:128-f80:128-n8:16:32:64-S128"
target triple = "x86_64-unknown-linux-gnu"

define i32 @f(ptr byval(i32) %p) {
  %v = load i32, ptr %p, align 4
  ret i32 %v
}
define i32 @main() {
  %a = alloca i32, align 4
  store i32 39, ptr %a, align 4
  %xa = ptrtoint ptr %a to i64
  %r = inttoptr i64 %xa to ptr
  %v = call i32 @f(ptr byval(i32) %r)
  ret i32 %v
}
