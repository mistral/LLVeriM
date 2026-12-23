; byval (LangRef "Parameter Attributes", `call`): the callee's parameter is byval, the call
; site's argument is not, so caller and callee disagree on who copies.
define i32 @g(ptr byval(i32) align 4 %p) {
  store i32 1, ptr %p, align 4
  ret i32 0
}
define i32 @main() {
  %a = alloca i32, align 4
  store i32 7, ptr %a, align 4
  %r = call i32 @g(ptr %a)
  %v = load i32, ptr %a, align 4
  ret i32 %v
}
