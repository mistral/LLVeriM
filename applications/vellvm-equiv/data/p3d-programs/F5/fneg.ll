; P3d F5: fneg and fdiv by a negative, then fptosi
define i32 @main() {
entry:
  %a = fneg double 12.0
  %b = fdiv double %a, -4.0
  %r = fptosi double %b to i32
  ret i32 %r
}
