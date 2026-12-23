; TinyGo's six-argument syscall template (compiler/syscall.go), without ~{memory}: getpid(), which
; reads no buffer, so the call is defined without the clobber. Returns 0 when the pid is positive.
; TinyGo's code is under the BSD 3-Clause License; see llvm2lean/THIRD-PARTY.md.
target datalayout = "e-m:e-p270:32:32-p271:32:32-p272:64:64-i64:64-i128:128-f80:128-n8:16:32:64-S128"
target triple = "x86_64-unknown-linux-gnu"

define i32 @main() {
  %p = call i64 asm sideeffect "syscall", "={rax},0,{rdi},{rsi},{rdx},{r10},{r8},{r9},~{rcx},~{r11}"(i64 39, i64 0, i64 0, i64 0, i64 0, i64 0, i64 0)
  %ok = icmp sgt i64 %p, 0
  %r = select i1 %ok, i32 0, i32 1
  ret i32 %r
}
