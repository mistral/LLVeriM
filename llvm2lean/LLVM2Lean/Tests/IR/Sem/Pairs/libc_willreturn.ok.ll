; exit without willreturn: exit status 3.
define i32 @main() {
  call void @exit(i32 3)
  ret i32 0
}
declare void @exit(i32)
