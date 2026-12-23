; D-0040: contract fusion. a = b = 1 + 2^-27, c = -(1 + 2^-26).
; Unfused: a*b = 1 + 2^-26 + 2^-54 rounds to 1 + 2^-26, so s = 0 and main returns 1.
; Fused (fma(a, b, c)): s = 2^-54, so main returns 0.
define i32 @main() {
entry:
  %m = fmul contract double 0x3FF0000002000000, 0x3FF0000002000000
  %s = fadd contract double %m, 0xBFF0000004000000
  %z = fcmp oeq double %s, 0.000000e+00
  %r = zext i1 %z to i32
  ret i32 %r
}
