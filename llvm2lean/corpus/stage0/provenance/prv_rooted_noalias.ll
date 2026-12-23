; Provenance through integers: a round trip of a noalias parameter inside the callee. Ours:
; unsupported (a rooted contributor: another exposed provenance of the block could be the one
; used). llubi: ret 31 (it ignores noalias).
target datalayout = "e-m:e-p270:32:32-p271:32:32-p272:64:64-i64:64-i128:128-f80:128-n8:16:32:64-S128"
target triple = "x86_64-unknown-linux-gnu"

define i32 @f(ptr noalias %p) {
  %x = ptrtoint ptr %p to i64
  %r = inttoptr i64 %x to ptr
  %v = load i32, ptr %r, align 4
  ret i32 %v
}
define i32 @main() {
  %a = alloca i32, align 4
  store i32 31, ptr %a, align 4
  %v = call i32 @f(ptr %a)
  ret i32 %v
}
