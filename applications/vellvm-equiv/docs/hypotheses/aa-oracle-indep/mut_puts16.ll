; aa.oracle-indep control for mut_puts.ll (A4, puts of pointer bytes): the same program with an 8-byte
; @buf, so that Vellvm's entry memory ends 8 bytes lower and %p's block lands 16-aligned (base 64).
; The puts link fails here at R = {%p's block}: the reached head's log entry has base 0 mod 16.
; Vellvm prints the low address byte 64 ("@").
target datalayout = "e-m:e-p270:32:32-p271:32:32-p272:64:64-i64:64-i128:128-f80:128-n8:16:32:64-S128"
target triple = "x86_64-unknown-linux-gnu"

@buf = global [8 x i8] zeroinitializer

declare ptr @malloc(i64)
declare i32 @puts(ptr)

define i32 @main() {
  %p = call ptr @malloc(i64 8)
  %q = call ptr @malloc(i64 8)
  store ptr %p, ptr @buf, align 1
  %c = call i32 @puts(ptr @buf)
  ret i32 0
}
