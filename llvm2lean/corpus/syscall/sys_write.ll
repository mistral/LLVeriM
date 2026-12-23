; TinyGo's three-argument syscall template (compiler/syscall.go), without the ~{memory} clobber:
; write(1, "hello\n", 6). The kernel reads the buffer, which the constraints do not declare, so
; the semantics makes the call UB; the native run prints the line and exits with 6.
; TinyGo's code is under the BSD 3-Clause License; see llvm2lean/THIRD-PARTY.md.
target datalayout = "e-m:e-p270:32:32-p271:32:32-p272:64:64-i64:64-i128:128-f80:128-n8:16:32:64-S128"
target triple = "x86_64-unknown-linux-gnu"

@msg = private constant [6 x i8] c"hello\0A"

define i32 @main() {
  %a = ptrtoint ptr @msg to i64
  %r = call i64 asm sideeffect "syscall", "={rax},0,{rdi},{rsi},{rdx},~{rcx},~{r11}"(i64 1, i64 1, i64 %a, i64 6)
  %t = trunc i64 %r to i32
  ret i32 %t
}
