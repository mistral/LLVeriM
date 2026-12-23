; Control for D-0055: the same program with ptrtoint, which exposes %a, in place of ptrtoaddr.
; ret i32 2 on both sides (LLVM2Lean: exposure answers for %a, every definition being optnone).
target datalayout = "e-m:e-p270:32:32-p271:32:32-p272:64:64-i64:64-i128:128-f80:128-n8:16:32:64-S128"
target triple = "x86_64-unknown-linux-gnu"

define i32 @main() noinline optnone {
  %a = alloca i32, align 4
  store i32 1, ptr %a, align 4
  %ai = ptrtoint ptr %a to i64
  %q = inttoptr i64 %ai to ptr
  store i32 2, ptr %q, align 4
  %v = load i32, ptr %a, align 4
  ret i32 %v
}
