; Provenance through integers: the integer is spilled to memory and reloaded (the -O0 shape); both
; readings define the access. Ours: unsupported (the slice stops at the load: stage 3).
; llubi: ret 23.
target datalayout = "e-m:e-p270:32:32-p271:32:32-p272:64:64-i64:64-i128:128-f80:128-n8:16:32:64-S128"
target triple = "x86_64-unknown-linux-gnu"

define i32 @main() {
  %a = alloca i32, align 4
  %slot = alloca i64, align 8
  store i32 23, ptr %a, align 4
  %xa = ptrtoint ptr %a to i64
  store i64 %xa, ptr %slot, align 8
  %i = load i64, ptr %slot, align 8
  %r = inttoptr i64 %i to ptr
  %v = load i32, ptr %r, align 4
  ret i32 %v
}
