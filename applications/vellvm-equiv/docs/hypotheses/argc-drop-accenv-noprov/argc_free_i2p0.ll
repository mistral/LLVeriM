; F3 at a free call head: the first operand is `inttoptr i64 0`, an L pointer `.noprov 0`.
declare void @free(ptr)

define i32 @main(i32 %argc, ptr %argv) {
entry:
  %z = inttoptr i64 0 to ptr
  call void @free(ptr %z)
  ret i32 0
}
