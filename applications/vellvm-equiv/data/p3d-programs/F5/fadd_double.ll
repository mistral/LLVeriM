; P3d F5: fadd/fmul/fsub/fdiv on double, then fptosi (NaN-free: every value is finite)
define i32 @main() {
entry:
  %a = fadd double 1.5, 2.25
  %b = fmul double %a, 4.0
  %c = fsub double %b, 0.5
  %d = fdiv double %c, 2.0
  %r = fptosi double %d to i32
  ret i32 %r
}
