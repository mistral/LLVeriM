; zeroext on both the callee's parameter and the call site's argument.
define i32 @f(i8 zeroext %x) {
  %w = zext i8 %x to i32
  ret i32 %w
}
define i32 @main() {
  %r = call i32 @f(i8 zeroext 7)
  ret i32 %r
}
