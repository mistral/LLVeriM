define i32 @main() {
  %a = alloca [2 x i32], align 4
  %i = ptrtoint ptr %a to i64
  %q = inttoptr i64 %i to ptr
  %r = getelementptr i8, ptr %q, i64 4
  %j = ptrtoint ptr %r to i64
  %d = sub i64 %j, %i
  %v = trunc i64 %d to i32
  ret i32 %v
}
