; TinyGo's six-argument syscall template (compiler/syscall.go), without ~{memory}: exit_group(7),
; which reads no buffer, so the call is defined without the clobber and ends the process with 7.
; TinyGo's code is under the BSD 3-Clause License; see llvm2lean/THIRD-PARTY.md.
target datalayout = "e-m:e-p270:32:32-p271:32:32-p272:64:64-i64:64-i128:128-f80:128-n8:16:32:64-S128"
target triple = "x86_64-unknown-linux-gnu"

define i32 @main() {
  %r = call i64 asm sideeffect "syscall", "={rax},0,{rdi},{rsi},{rdx},{r10},{r8},{r9},~{rcx},~{r11}"(i64 231, i64 7, i64 0, i64 0, i64 0, i64 0, i64 0)
  unreachable
}
