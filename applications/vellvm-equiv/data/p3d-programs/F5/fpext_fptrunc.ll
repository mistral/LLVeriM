; P3d F5: fpext and fptrunc on exactly representable values (no NaN, no rounding)
define i32 @main() {
entry:
  %a = fpext float 2.5 to double
  %b = fmul double %a, 4.0
  %c = fptrunc double %b to float
  %r = fptosi float %c to i32
  ret i32 %r
}
