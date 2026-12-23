; `double` in memory (alloca/store/load) and a `double` parameter and result.
define double @f(double %x) {
entry:
  %p = alloca double, align 8
  store double %x, ptr %p, align 8
  %y = load double, ptr %p, align 8
  %z = fadd double %y, 1.0
  ret double %z
}

define i32 @main() {
entry:
  %a = call double @f(double 2.0)
  %r = fptosi double %a to i32
  ret i32 %r
}
