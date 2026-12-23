; noreturn on a call site: the call returns.
define void @f() {
  ret void
}
define i32 @main() {
  call void @f() noreturn
  ret i32 3
}
