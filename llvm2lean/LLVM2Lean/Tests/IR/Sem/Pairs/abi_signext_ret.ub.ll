; signext on the callee's result only (LangRef c46feed:1323-1325): refused at the call, before the callee
; runs, so the callee's exit(3) is never reached.
declare void @exit(i32)
define signext i8 @f() {
  call void @exit(i32 3)
  unreachable
}
define i32 @main() {
  %r = call i8 @f()
  %w = sext i8 %r to i32
  ret i32 %w
}
