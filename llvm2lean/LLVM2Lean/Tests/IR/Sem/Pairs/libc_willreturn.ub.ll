; exit declared willreturn: it ends the program, so the claim is false (Libc.prelude).
define i32 @main() {
  call void @exit(i32 3)
  ret i32 0
}
declare void @exit(i32) willreturn
