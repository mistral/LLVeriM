; Provenance through integers: the contributing block is freed, a new exposed block is allocated,
; and the old integer is cast and read: defined by exposure if the new block reuses the
; address, UB by data flow. Ours: unsupported (a dead resolved block). llubi: UB (it does not
; reuse the address).
target datalayout = "e-m:e-p270:32:32-p271:32:32-p272:64:64-i64:64-i128:128-f80:128-n8:16:32:64-S128"
target triple = "x86_64-unknown-linux-gnu"

define i32 @main() {
  %p = call ptr @malloc(i64 8)
  %x = ptrtoint ptr %p to i64
  call void @free(ptr %p)
  %q = call ptr @malloc(i64 8)
  %xq = ptrtoint ptr %q to i64
  store i32 5, ptr %q, align 4
  %r = inttoptr i64 %x to ptr
  %v = load i32, ptr %r, align 4
  call void @free(ptr %q)
  ret i32 %v
}
declare ptr @malloc(i64)
declare void @free(ptr)
