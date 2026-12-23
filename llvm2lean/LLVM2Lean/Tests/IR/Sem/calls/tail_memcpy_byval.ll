target datalayout = "e-m:e-p270:32:32-p271:32:32-p272:64:64-i64:64-i128:128-f80:128-n8:16:32:64-S128"
target triple = "x86_64-unknown-linux-gnu"

declare void @llvm.memcpy.p0.p0.i64(ptr, ptr, i64, i1)

; LangRef `call`: `tail` implies "that the callee does not access any value derived from the
; caller's stack frame, which is torn down before the callee runs. That covers allocas, va_args,
; and byval arguments" (LangRef c46feed:14193-14200). The memcpy reads %s.
define void @f(ptr byval(i32) align 4 %s, ptr %out) {
  tail call void @llvm.memcpy.p0.p0.i64(ptr align 4 %out, ptr align 4 %s, i64 4, i1 false)
  ret void
}

; Not a control: the same read of an alloca under `tail` (LangRef `tail` covers allocas), which LLVM
; reads as the call not accessing it (no `byval` argument): the tests expect UB from `main2`
; (`Mem.tailAllocaMsg`). The defined control is `Pairs/calls_tail_memcpy_byval.ok.ll`.
define void @g(ptr %out) {
  %a = alloca i32, align 4
  store i32 9, ptr %a, align 4
  tail call void @llvm.memcpy.p0.p0.i64(ptr align 4 %out, ptr align 4 %a, i64 4, i1 false)
  ret void
}

define i32 @main() {
  %x = alloca i32, align 4
  %o = alloca i32, align 4
  store i32 7, ptr %x, align 4
  call void @f(ptr byval(i32) align 4 %x, ptr %o)
  %v = load i32, ptr %o, align 4
  ret i32 %v
}

define i32 @main2() {
  %o = alloca i32, align 4
  call void @g(ptr %o)
  %v = load i32, ptr %o, align 4
  ret i32 %v
}
