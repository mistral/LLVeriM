; returned on a call-site argument: the callee returns the argument.
define i32 @f(i32 %x) {
  ret i32 %x
}
define i32 @main() {
  %r = call i32 @f(i32 returned 3)
  ret i32 %r
}
