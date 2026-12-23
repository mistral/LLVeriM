; Provenance through integers: a tagged pointer, the tag in the low bits (ptrtoint %a | 3), read
; back and cleared (& -8) before the access. Ours: ret 102. llubi: ret 102.
target datalayout = "e-m:e-p270:32:32-p271:32:32-p272:64:64-i64:64-i128:128-f80:128-n8:16:32:64-S128"
target triple = "x86_64-unknown-linux-gnu"

define i32 @main() {
  %a = alloca i64, align 8
  store i64 99, ptr %a, align 8
  %x = ptrtoint ptr %a to i64
  %t = or i64 %x, 3
  %tag = and i64 %t, 7
  %u = and i64 %t, -8
  %r = inttoptr i64 %u to ptr
  %v = load i64, ptr %r, align 8
  %s = add i64 %v, %tag
  %w = trunc i64 %s to i32
  ret i32 %w
}
