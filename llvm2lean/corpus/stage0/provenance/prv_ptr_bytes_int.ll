; Provenance through integers: pointer bytes loaded as an integer (provenance stripped without
; exposure, LangRef c46feed:13698), then inttoptr. Ours: unsupported (the integer reaches the
; cast through a load). llubi: UB (nothing is exposed).
target datalayout = "e-m:e-p270:32:32-p271:32:32-p272:64:64-i64:64-i128:128-f80:128-n8:16:32:64-S128"
target triple = "x86_64-unknown-linux-gnu"

define i32 @main() {
  %a = alloca i32, align 4
  %slot = alloca ptr, align 8
  store i32 3, ptr %a, align 4
  store ptr %a, ptr %slot, align 8
  %i = load i64, ptr %slot, align 8
  %r = inttoptr i64 %i to ptr
  %v = load i32, ptr %r, align 4
  ret i32 %v
}
