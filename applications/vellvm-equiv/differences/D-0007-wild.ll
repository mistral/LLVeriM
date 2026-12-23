; D-0007, wild base: a getelementptr inbounds off a pointer without
; provenance (inttoptr) at a nonzero address that no live block holds. The integer comes from a
; malloc'd block that is freed before the cast, so the address is in no live exposed block.
; Vellvm: ret i32 2 (inbounds is checked only off address 0; the result is x+104 with wildcard
; provenance). LLVM2Lean v0.3.1: ret poison (the inbounds rule is checked against the sole
; contributing block, which x+104 leaves; the icmp and the select are then poison).
; Control D-0007-wild-ctl.ll: the same without inbounds, ret 2 on both sides.
target datalayout = "e-m:e-p270:32:32-p271:32:32-p272:64:64-i64:64-i128:128-f80:128-n8:16:32:64-S128"
target triple = "x86_64-unknown-linux-gnu"

declare ptr @malloc(i64)
declare void @free(ptr)

define i32 @main() {
  %a = call ptr @malloc(i64 16)
  %x = ptrtoint ptr %a to i64
  call void @free(ptr %a)
  %y = add i64 %x, 4
  %p = inttoptr i64 %y to ptr
  %q = getelementptr inbounds i8, ptr %p, i64 100
  %c = icmp eq ptr %q, null
  %r = select i1 %c, i32 1, i32 2
  ret i32 %r
}
