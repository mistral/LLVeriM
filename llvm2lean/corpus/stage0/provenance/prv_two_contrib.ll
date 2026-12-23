; Provenance through integers: two contributing blocks, inttoptr(ptrtoint %a + (ptrtoint %b -
; ptrtoint %b)); the address picks %a (x - x contributes). Ours: ret 11, resolved to %a;
; unsupported in a layout where %b ends where %a starts (no unique contributor).
; llubi: ret 11.
target datalayout = "e-m:e-p270:32:32-p271:32:32-p272:64:64-i64:64-i128:128-f80:128-n8:16:32:64-S128"
target triple = "x86_64-unknown-linux-gnu"

define i32 @main() {
  %a = alloca i32, align 4
  %b = alloca i32, align 4
  store i32 11, ptr %a, align 4
  store i32 13, ptr %b, align 4
  %xa = ptrtoint ptr %a to i64
  %xb = ptrtoint ptr %b to i64
  %d = sub i64 %xb, %xb
  %y = add i64 %xa, %d
  %r = inttoptr i64 %y to ptr
  %v = load i32, ptr %r, align 4
  ret i32 %v
}
