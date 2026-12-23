define i32 @main() {
entry:
  %p = alloca i32
  store i32 5, ptr %p
  %i = ptrtoint ptr %p to i64
  %q = inttoptr i64 %i to ptr
  %v = load i32, ptr %q
  ret i32 %v
}
