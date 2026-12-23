; Provenance through integers: free through a round-tripped pointer 4 bytes into the block. Ours:
; UB (free not at the start of a block). llubi: UB.
target datalayout = "e-m:e-p270:32:32-p271:32:32-p272:64:64-i64:64-i128:128-f80:128-n8:16:32:64-S128"
target triple = "x86_64-unknown-linux-gnu"

define i32 @main() {
  %p = call ptr @malloc(i64 8)
  %x = ptrtoint ptr %p to i64
  %y = add i64 %x, 4
  %r = inttoptr i64 %y to ptr
  call void @free(ptr %r)
  ret i32 0
}
declare ptr @malloc(i64)
declare void @free(ptr)
