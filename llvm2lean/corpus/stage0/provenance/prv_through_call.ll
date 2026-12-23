; Provenance through integers: the integer passes through a call argument and return. Ours:
; unsupported (the slice stops at call: stage 2). llubi: ret 25.
target datalayout = "e-m:e-p270:32:32-p271:32:32-p272:64:64-i64:64-i128:128-f80:128-n8:16:32:64-S128"
target triple = "x86_64-unknown-linux-gnu"

define i64 @id(i64 %v) {
  ret i64 %v
}
define i32 @main() {
  %a = alloca i32, align 4
  store i32 25, ptr %a, align 4
  %xa = ptrtoint ptr %a to i64
  %i = call i64 @id(i64 %xa)
  %r = inttoptr i64 %i to ptr
  %v = load i32, ptr %r, align 4
  ret i32 %v
}
