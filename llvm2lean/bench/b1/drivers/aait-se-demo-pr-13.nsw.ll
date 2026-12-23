; ---- aait-se-demo-pr-13, UB probe: m = INT32_MAX ----
; Buggy: `add nsw i32 m, 1` overflows to poison, and `srem` by a poison divisor is UB.
; Fixed: 15 % INT32_MAX = 15.
define i32 @main() {
  %r = call i32 @_Z15modulo_multiplyiii(i32 3, i32 5, i32 2147483647)
  %c = call i32 @chk(i32 1, i32 %r, i32 15)
  ret i32 %c
}
