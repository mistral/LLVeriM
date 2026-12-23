; sret(i32) on both sides of the call.
define void @g(ptr sret(i32) align 4 %out) {
  store i32 5, ptr %out, align 4
  ret void
}
define i32 @main() {
  %s = alloca i32, align 4
  call void @g(ptr sret(i32) align 4 %s)
  %v = load i32, ptr %s, align 4
  ret i32 %v
}
