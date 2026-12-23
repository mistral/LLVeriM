; Provenance through integers: the integer passes through a phi. Ours: unsupported (the slice stops
; at phi: stage 2). llubi: ret 21.
target datalayout = "e-m:e-p270:32:32-p271:32:32-p272:64:64-i64:64-i128:128-f80:128-n8:16:32:64-S128"
target triple = "x86_64-unknown-linux-gnu"

define i32 @main() {
entry:
  %a = alloca i32, align 4
  store i32 21, ptr %a, align 4
  %xa = ptrtoint ptr %a to i64
  %c = icmp ne i64 %xa, 0
  br i1 %c, label %l, label %r
l:
  br label %join
r:
  br label %join
join:
  %p = phi i64 [ %xa, %l ], [ %xa, %r ]
  %q = inttoptr i64 %p to ptr
  %v = load i32, ptr %q, align 4
  ret i32 %v
}
