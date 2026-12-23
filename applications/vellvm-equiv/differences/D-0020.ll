define i32 @main() {
entry:
  %p = alloca i32
  %i = ptrtoint ptr %p to i64
  %t = trunc i64 %i to i32
  ret i32 %t
}
