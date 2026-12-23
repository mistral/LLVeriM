; D-0007, wild base inside a live exposed block: a getelementptr
; inbounds off inttoptr(x+4), where x is the address of a live alloca exposed by ptrtoint, to
; x+104, out of the block. Nothing is accessed.
; Vellvm: ret i32 2 (inbounds is not checked off a nonzero address). LLVM2Lean v0.3.1: ret poison
; (inbounds against the sole contributing block, which the result leaves).
; Control D-0007-wild-live-ctl.ll: the same without inbounds, ret 2 on both sides.
target datalayout = "e-m:e-p270:32:32-p271:32:32-p272:64:64-i64:64-i128:128-f80:128-n8:16:32:64-S128"
target triple = "x86_64-unknown-linux-gnu"

define i32 @main() {
  %a = alloca [16 x i8], align 16
  %x = ptrtoint ptr %a to i64
  %y = add i64 %x, 4
  %p = inttoptr i64 %y to ptr
  %q = getelementptr inbounds i8, ptr %p, i64 100
  %c = icmp eq ptr %q, null
  %r = select i1 %c, i32 1, i32 2
  ret i32 %r
}
