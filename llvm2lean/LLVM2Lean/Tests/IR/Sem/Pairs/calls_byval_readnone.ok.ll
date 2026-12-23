; Control of calls/byval_readnone.ll: the byval copy through a readonly parameter.
target datalayout = "e-m:e-p270:32:32-p271:32:32-p272:64:64-i64:64-i128:128-f80:128-n8:16:32:64-S128"
target triple = "x86_64-unknown-linux-gnu"

define i32 @g(ptr byval(i32) align 4 %x) {
  %v = load i32, ptr %x, align 4
  ret i32 %v
}

; LangRef readnone: "If a function reads from or writes to a readnone pointer argument, the
; behavior is undefined." The byval copy is a memcpy read through %p.
define i32 @f(ptr readonly %p) {
  %r = call i32 @g(ptr byval(i32) align 4 %p)
  ret i32 %r
}

define i32 @main() {
  %a = alloca i32, align 4
  store i32 7, ptr %a, align 4
  %r = call i32 @f(ptr %a)
  ret i32 %r
}
