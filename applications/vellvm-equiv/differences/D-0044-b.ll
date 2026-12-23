define i32 @main() {
entry:
  %a = alloca i32, align 4
  %q = getelementptr i8, ptr %a, i64 8
  store [0 x i32] zeroinitializer, ptr %q
  ret i32 0
}
