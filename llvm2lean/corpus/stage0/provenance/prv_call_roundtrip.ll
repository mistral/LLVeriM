; Provenance through integers: a call through inttoptr(ptrtoint @f). Ours: ret 23, the callee
; resolved through the contributor @f (a function's block has size 0: the address must be
; its base). llubi: ret 23.
target datalayout = "e-m:e-p270:32:32-p271:32:32-p272:64:64-i64:64-i128:128-f80:128-n8:16:32:64-S128"
target triple = "x86_64-unknown-linux-gnu"

define i32 @f() {
  ret i32 23
}
define i32 @main() {
  %x = ptrtoint ptr @f to i64
  %r = inttoptr i64 %x to ptr
  %v = call i32 %r()
  ret i32 %v
}
