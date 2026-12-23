; signext on the callee's result and on the call site's: the callee exits with status 3.
declare void @exit(i32)
define signext i8 @f() {
  call void @exit(i32 3)
  unreachable
}
define i32 @main() {
  %r = call signext i8 @f()
  %w = sext i8 %r to i32
  ret i32 %w
}
