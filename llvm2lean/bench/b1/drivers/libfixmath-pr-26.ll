; ---- libfixmath-pr-26: fix16_abs(x) on a 16.16 fixed-point i32 ----
; want = |x|, with |INT32_MIN| wrapping to INT32_MIN (the fixed version negates as uint32_t).
; main returns the number of inputs whose result differs from want (0 = all correct).
; #1..#5 agree; #6 is the bug input, last so the agreeing lines print first: in the buggy
; version `sub nsw i32 0, INT32_MIN` is poison, and passing it on to a noundef parameter is UB.
define i32 @main() {
  %r1 = call i32 @fix16_abs(i32 0)
  %c1 = call i32 @chk(i32 1, i32 %r1, i32 0)
  %r2 = call i32 @fix16_abs(i32 98304)                 ; 1.5
  %c2 = call i32 @chk(i32 2, i32 %r2, i32 98304)
  %r3 = call i32 @fix16_abs(i32 -98304)                ; -1.5
  %c3 = call i32 @chk(i32 3, i32 %r3, i32 98304)
  %r4 = call i32 @fix16_abs(i32 2147483647)            ; INT32_MAX
  %c4 = call i32 @chk(i32 4, i32 %r4, i32 2147483647)
  %r5 = call i32 @fix16_abs(i32 -2147483647)           ; -INT32_MAX
  %c5 = call i32 @chk(i32 5, i32 %r5, i32 2147483647)
  %r6 = call i32 @fix16_abs(i32 -2147483648)           ; INT32_MIN
  %c6 = call i32 @chk(i32 6, i32 %r6, i32 -2147483648)
  %s2 = add i32 %c1, %c2
  %s3 = add i32 %s2, %c3
  %s4 = add i32 %s3, %c4
  %s5 = add i32 %s4, %c5
  %s6 = add i32 %s5, %c6
  ret i32 %s6
}
