; Control of calls/byval_memnone.ll: the copying caller is memory(read).
target datalayout = "e-m:e-p270:32:32-p271:32:32-p272:64:64-i64:64-i128:128-f80:128-n8:16:32:64-S128"
target triple = "x86_64-unknown-linux-gnu"

@G = global i32 7, align 4

define i32 @g(ptr byval(i32) align 4 %x) {
  %v = load i32, ptr %x, align 4
  ret i32 %v
}

; memory(none): the caller copies @G (a memcpy read of a global) for the byval argument.
define i32 @f() memory(read) {
  %r = call i32 @g(ptr byval(i32) align 4 @G)
  ret i32 %r
}

define i32 @main() {
  %r = call i32 @f()
  ret i32 %r
}
