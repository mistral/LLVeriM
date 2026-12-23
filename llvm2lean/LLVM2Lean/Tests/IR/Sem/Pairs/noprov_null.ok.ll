define i32 @main() {
  %a = alloca i32, align 4
  store i32 7, ptr %a, align 4
  %q = inttoptr i64 0 to ptr
  %v = load i32, ptr %a, align 4
  ret i32 %v
}
