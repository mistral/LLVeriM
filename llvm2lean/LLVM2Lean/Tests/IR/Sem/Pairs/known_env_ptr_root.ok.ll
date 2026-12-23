; Control: the same program, @f's parameter not readonly.
declare void @ext(ptr)
define void @put(ptr %q) {
  store i32 7, ptr %q, align 4
  ret void
}
define void @f(ptr %p) {
  call void @ext(ptr %p)
  ret void
}
define i32 @main() {
  %a = alloca i32, align 4
  store i32 1, ptr %a, align 4
  call void @f(ptr %a)
  %v = load i32, ptr %a, align 4
  ret i32 %v
}
