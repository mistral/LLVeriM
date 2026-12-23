; noreturn: the function ends the program with exit(7) instead of returning.
declare void @exit(i32)
define void @f() noreturn {
  call void @exit(i32 7)
  unreachable
}
define i32 @main() {
  call void @f()
  ret i32 3
}
