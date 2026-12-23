; Provenance through integers: the slice through a wider ptrtoint, trunc, freeze, xor, sub and
; add. Ours: ret 35. llubi: ret 35.
target datalayout = "e-m:e-p270:32:32-p271:32:32-p272:64:64-i64:64-i128:128-f80:128-n8:16:32:64-S128"
target triple = "x86_64-unknown-linux-gnu"

define i32 @main() {
  %a = alloca i32, align 4
  store i32 35, ptr %a, align 4
  %x = ptrtoint ptr %a to i128
  %t = trunc i128 %x to i64
  %f = freeze i64 %t
  %k1 = xor i64 %f, 1234567
  %k2 = xor i64 %k1, 1234567
  %s1 = sub i64 %k2, 100
  %s2 = add i64 %s1, 100
  %r = inttoptr i64 %s2 to ptr
  %v = load i32, ptr %r, align 4
  ret i32 %v
}
