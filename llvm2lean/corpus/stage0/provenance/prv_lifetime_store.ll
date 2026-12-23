; Provenance through integers: a store through a round trip after the contributing alloca's
; lifetime ended. Ours: unsupported (a dead resolved block). llubi: UB (a dead object).
target datalayout = "e-m:e-p270:32:32-p271:32:32-p272:64:64-i64:64-i128:128-f80:128-n8:16:32:64-S128"
target triple = "x86_64-unknown-linux-gnu"

define i32 @main() {
  %a = alloca i32, align 4
  call void @llvm.lifetime.start.p0(ptr %a)
  %x = ptrtoint ptr %a to i64
  call void @llvm.lifetime.end.p0(ptr %a)
  %r = inttoptr i64 %x to ptr
  store i32 0, ptr %r, align 4
  ret i32 0
}
declare void @llvm.lifetime.start.p0(ptr)
declare void @llvm.lifetime.end.p0(ptr)
