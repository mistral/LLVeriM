; ---- libass-pr-261: mult_alpha(a, b), product of two alpha values ----
; want = the fixed contract: a - (a*b + 127)/255 + b, exact in 64 bits; for a = 0 it is b.
; main returns the number of inputs whose result differs from want (0 = all correct).
; #1, #2 are bug inputs (b > 0xFF: (0xFF - b) wraps in u32); #3..#7 agree.
define i32 @main() {
  %r1 = call i32 @mult_alpha(i32 0, i32 256)
  %c1 = call i32 @chk(i32 1, i32 %r1, i32 256)
  %r2 = call i32 @mult_alpha(i32 0, i32 1000)
  %c2 = call i32 @chk(i32 2, i32 %r2, i32 1000)
  %r3 = call i32 @mult_alpha(i32 0, i32 0)
  %c3 = call i32 @chk(i32 3, i32 %r3, i32 0)
  %r4 = call i32 @mult_alpha(i32 0, i32 255)
  %c4 = call i32 @chk(i32 4, i32 %r4, i32 255)
  %r5 = call i32 @mult_alpha(i32 128, i32 128)
  %c5 = call i32 @chk(i32 5, i32 %r5, i32 192)
  %r6 = call i32 @mult_alpha(i32 255, i32 77)
  %c6 = call i32 @chk(i32 6, i32 %r6, i32 255)
  %r7 = call i32 @mult_alpha(i32 255, i32 255)
  %c7 = call i32 @chk(i32 7, i32 %r7, i32 255)
  %s2 = add i32 %c1, %c2
  %s3 = add i32 %s2, %c3
  %s4 = add i32 %s3, %c4
  %s5 = add i32 %s4, %c5
  %s6 = add i32 %s5, %c6
  %s7 = add i32 %s6, %c7
  ret i32 %s7
}
