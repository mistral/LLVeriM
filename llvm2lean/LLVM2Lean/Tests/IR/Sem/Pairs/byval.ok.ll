; byval on both sides: the callee writes its copy, main's object keeps 7.
define i32 @g(ptr byval(i32) align 4 %p) {
  store i32 1, ptr %p, align 4
  ret i32 0
}
define i32 @main() {
  %a = alloca i32, align 4
  store i32 7, ptr %a, align 4
  %r = call i32 @g(ptr byval(i32) align 4 %a)
  %v = load i32, ptr %a, align 4
  ret i32 %v
}
