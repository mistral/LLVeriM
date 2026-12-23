declare void @free(ptr)
define i32 @main(i32 %argc, ptr %argv) {
  call void @free(ptr poison)
  ret i32 0
}
