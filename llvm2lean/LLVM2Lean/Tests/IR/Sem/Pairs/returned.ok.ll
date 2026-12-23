; returned: the callee returns its `returned` argument.
define i32 @f(i32 returned %x) {
  ret i32 %x
}
define i32 @main() {
  %r = call i32 @f(i32 3)
  ret i32 %r
}
