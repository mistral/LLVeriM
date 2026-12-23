; An access group that no llvm.loop.parallel_accesses lists: no claim (LangRef c46feed, access
; groups). Defined, in the first stage of --exact too.
target datalayout = "e-m:e-p270:32:32-p271:32:32-p272:64:64-i64:64-i128:128-f80:128-n8:16:32:64-S128"
target triple = "x86_64-unknown-linux-gnu"

define i32 @main() {
entry:
  %p = alloca i32, align 4
  store i32 4, ptr %p, align 4, !llvm.access.group !20
  %v = load i32, ptr %p, align 4, !llvm.access.group !20
  ret i32 %v
}

!20 = distinct !{}
