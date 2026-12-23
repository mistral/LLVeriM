declare ptr @malloc(i64)
define i32 @main() {
  %p = call ptr @malloc(i64 9223372036854775808)
  store i32 7, ptr %p, align 4
  %v = load i32, ptr %p, align 4
  ret i32 %v
}
