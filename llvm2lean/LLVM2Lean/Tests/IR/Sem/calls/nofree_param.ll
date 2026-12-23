target datalayout = "e-m:e-p270:32:32-p271:32:32-p272:64:64-i64:64-i128:128-f80:128-n8:16:32:64-S128"
target triple = "x86_64-unknown-linux-gnu"

declare ptr @malloc(i64)
declare void @free(ptr)

; LangRef nofree (parameter): "Notably, it is still possible to free the underlying object
; through a pointer that is not based on the argument."  %q is not based on %p.
define void @f(ptr nofree readnone captures(none) %p, ptr %q) {
  call void @free(ptr %q)
  ret void
}

define i32 @main() {
  %m = call ptr @malloc(i64 4)
  %z = icmp eq ptr %m, null
  br i1 %z, label %out, label %go
go:
  call void @f(ptr %m, ptr %m)
  ret i32 0
out:
  ret i32 1
}
