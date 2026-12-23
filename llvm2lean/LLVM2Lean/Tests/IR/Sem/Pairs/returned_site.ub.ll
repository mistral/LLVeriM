; returned on a call-site argument: the callee's result (5) is not the argument (3).
define i32 @f(i32 %x) {
  ret i32 5
}
define i32 @main() {
  %r = call i32 @f(i32 returned 3)
  ret i32 %r
}
