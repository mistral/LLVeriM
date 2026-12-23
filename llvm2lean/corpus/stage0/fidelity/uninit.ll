define i32 @main() {
entry:
  %p = alloca i32
  %v = load i32, ptr %p
  ret i32 %v
}
