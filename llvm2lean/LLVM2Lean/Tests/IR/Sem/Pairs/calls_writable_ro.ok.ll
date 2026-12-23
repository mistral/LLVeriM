; Control of calls/writable_ro.ll: the store-back through a parameter that is not readonly.
target datalayout = "e-m:e-p270:32:32-p271:32:32-p272:64:64-i64:64-i128:128-f80:128-n8:16:32:64-S128"
target triple = "x86_64-unknown-linux-gnu"

; LangRef writable: "the first N bytes will be (non-atomically) loaded and stored back on entry to
; the function": a store through %p, based on @f's readonly argument, during @f's activation.
define void @g(ptr writable dereferenceable(4) %q) {
  ret void
}

define void @f(ptr %p) {
  call void @g(ptr %p)
  ret void
}

define i32 @main() {
  %a = alloca i32, align 4
  store i32 7, ptr %a, align 4
  call void @f(ptr %a)
  %v = load i32, ptr %a, align 4
  ret i32 %v
}
