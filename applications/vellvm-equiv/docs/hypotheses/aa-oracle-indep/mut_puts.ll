; aa.oracle-indep mutation (A4, puts of pointer bytes): the 8 mod 16 block's address is stored into
; a global buffer, which is printed with puts (InF6: puts' argument is a global named directly).
; No ptrtoint, icmp or integer load. Vellvm prints the low address byte 72 ("H\n"); LLVM2Lean prints
; its own placement's byte ("p\n" at det, "\x10\n" at Vellvm's list, "\n" at the relocation oracle).
; The return value (0) agrees: only stdout differs.
target datalayout = "e-m:e-p270:32:32-p271:32:32-p272:64:64-i64:64-i128:128-f80:128-n8:16:32:64-S128"
target triple = "x86_64-unknown-linux-gnu"

@buf = global [16 x i8] zeroinitializer

declare ptr @malloc(i64)
declare i32 @puts(ptr)

define i32 @main() {
  %p = call ptr @malloc(i64 8)
  %q = call ptr @malloc(i64 8)
  store ptr %p, ptr @buf, align 1
  %c = call i32 @puts(ptr @buf)
  ret i32 0
}
