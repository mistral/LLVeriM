; Provenance through integers: realloc of a round-tripped heap pointer. Ours: ret 41. llubi:
; unsupported (it has no realloc).
target datalayout = "e-m:e-p270:32:32-p271:32:32-p272:64:64-i64:64-i128:128-f80:128-n8:16:32:64-S128"
target triple = "x86_64-unknown-linux-gnu"

define i32 @main() {
  %p = call ptr @malloc(i64 8)
  store i32 41, ptr %p, align 4
  %x = ptrtoint ptr %p to i64
  %r = inttoptr i64 %x to ptr
  %q = call ptr @realloc(ptr %r, i64 16)
  %v = load i32, ptr %q, align 4
  call void @free(ptr %q)
  ret i32 %v
}
declare ptr @malloc(i64)
declare ptr @realloc(ptr, i64)
declare void @free(ptr)
