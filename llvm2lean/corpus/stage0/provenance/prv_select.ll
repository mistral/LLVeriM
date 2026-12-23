; Provenance through integers: the integer passes through a select. Ours: unsupported (the slice
; stops at select: stage 2). llubi: ret 19.
target datalayout = "e-m:e-p270:32:32-p271:32:32-p272:64:64-i64:64-i128:128-f80:128-n8:16:32:64-S128"
target triple = "x86_64-unknown-linux-gnu"

define i32 @main() {
  %a = alloca i32, align 4
  store i32 19, ptr %a, align 4
  %xa = ptrtoint ptr %a to i64
  %c = icmp ne i64 %xa, 0
  %s = select i1 %c, i64 %xa, i64 0
  %r = inttoptr i64 %s to ptr
  %v = load i32, ptr %r, align 4
  ret i32 %v
}
