; noreturn on a call site: the callee ends the program with exit(7).
declare void @exit(i32)
define void @f() {
  call void @exit(i32 7)
  unreachable
}
define i32 @main() {
  call void @f() noreturn
  ret i32 3
}
