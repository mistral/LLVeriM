; ---- libfixmath-pr-20: fix16_lerp32(a, b, f) = (a*(2^32 - f) + b*f) >> 32, 16.16 fixed point ----
; main returns the number of inputs whose result differs from want (0 = all correct).
; #1, #2 are bug inputs (f = 0: the buggy weight (u32)(0 - f) is 0, not 2^32); #3..#5 agree.
define i32 @main() {
  %r1 = call i32 @fix16_lerp32(i32 65536, i32 131072, i32 0)          ; lerp(1.0, 2.0, 0)   = 1.0
  %c1 = call i32 @chk(i32 1, i32 %r1, i32 65536)
  %r2 = call i32 @fix16_lerp32(i32 -65536, i32 0, i32 0)              ; lerp(-1.0, 0, 0)    = -1.0
  %c2 = call i32 @chk(i32 2, i32 %r2, i32 -65536)
  %r3 = call i32 @fix16_lerp32(i32 65536, i32 131072, i32 2147483648) ; lerp(1.0, 2.0, 1/2) = 1.5
  %c3 = call i32 @chk(i32 3, i32 %r3, i32 98304)
  %r4 = call i32 @fix16_lerp32(i32 -65536, i32 65536, i32 1073741824) ; lerp(-1, 1, 1/4)    = -0.5
  %c4 = call i32 @chk(i32 4, i32 %r4, i32 -32768)
  %r5 = call i32 @fix16_lerp32(i32 0, i32 0, i32 0)                   ; lerp(0, 0, 0)       = 0
  %c5 = call i32 @chk(i32 5, i32 %r5, i32 0)
  %s2 = add i32 %c1, %c2
  %s3 = add i32 %s2, %c3
  %s4 = add i32 %s3, %c4
  %s5 = add i32 %s4, %c5
  ret i32 %s5
}
