; Provenance through integers: the contributing block is freed before the cast and the access.
; Ours: unsupported (a dead resolved block: a wildcard resolved late may land in a live block
; at the same address). llubi: UB.
target datalayout = "e-m:e-p270:32:32-p271:32:32-p272:64:64-i64:64-i128:128-f80:128-n8:16:32:64-S128"
target triple = "x86_64-unknown-linux-gnu"

define i32 @main() {
  %p = call ptr @malloc(i64 8)
  %x = ptrtoint ptr %p to i64
  call void @free(ptr %p)
  %r = inttoptr i64 %x to ptr
  store i32 0, ptr %r, align 4
  ret i32 0
}
declare ptr @malloc(i64)
declare void @free(ptr)
