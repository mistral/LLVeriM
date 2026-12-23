; a call with a double argument and no memory instruction (rule-6 instance of equiv_F5_stmt).
define i32 @f(double %x) {
entry:
  %y = fmul double %x, 2.0
  %r = fptosi double %y to i32
  ret i32 %r
}

define i32 @main() {
entry:
  %r = call i32 @f(double 1.5)
  ret i32 %r
}
