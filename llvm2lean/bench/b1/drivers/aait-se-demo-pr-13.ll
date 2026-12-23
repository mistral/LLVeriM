; ---- aait-se-demo-pr-13: modulo_multiply(a, b, m) = (a * b) % m ----
; main returns the number of mismatches (0 = all correct).
; #1, #2 are bug inputs giving a wrong result (the buggy version divides by m + 1);
; #3..#6 agree (a * b < m).  The UB bug inputs are separate probes, since UB ends the run:
; aait-se-demo-pr-13.divzero.ll (m = -1) and aait-se-demo-pr-13.nsw.ll (m = INT32_MAX).
define i32 @main() {
  %r1 = call i32 @_Z15modulo_multiplyiii(i32 3, i32 5, i32 7)
  %c1 = call i32 @chk(i32 1, i32 %r1, i32 1)
  %r2 = call i32 @_Z15modulo_multiplyiii(i32 10, i32 10, i32 9)
  %c2 = call i32 @chk(i32 2, i32 %r2, i32 1)
  %r3 = call i32 @_Z15modulo_multiplyiii(i32 2, i32 3, i32 10)
  %c3 = call i32 @chk(i32 3, i32 %r3, i32 6)
  %r4 = call i32 @_Z15modulo_multiplyiii(i32 0, i32 5, i32 7)
  %c4 = call i32 @chk(i32 4, i32 %r4, i32 0)
  %r5 = call i32 @_Z15modulo_multiplyiii(i32 -4, i32 5, i32 100)
  %c5 = call i32 @chk(i32 5, i32 %r5, i32 -20)
  %r6 = call i32 @_Z15modulo_multiplyiii(i32 100, i32 100, i32 20000)
  %c6 = call i32 @chk(i32 6, i32 %r6, i32 10000)
  %s2 = add i32 %c1, %c2
  %s3 = add i32 %s2, %c3
  %s4 = add i32 %s3, %c4
  %s5 = add i32 %s4, %c5
  %s6 = add i32 %s5, %c6
  ret i32 %s6
}
