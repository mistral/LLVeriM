; Without noreturn the environment returns: ret 0.
define i32 @main() {
  call void @g()
  ret i32 0
}
declare void @g() willreturn nounwind
