; ---- aait-se-demo-pr-13, UB probe: m = -1 ----
; Buggy: m + 1 = 0, so `srem` divides by zero (immediate UB).  Fixed: 15 % -1 = 0.
define i32 @main() {
  %r = call i32 @_Z15modulo_multiplyiii(i32 3, i32 5, i32 -1)
  %c = call i32 @chk(i32 1, i32 %r, i32 0)
  ret i32 %c
}
