; Control: the copy in `@G` is `%q`, which is not based on the `captures(none)` parameter.
@G = global ptr null
declare void @ext()
define void @f(ptr captures(none) %p, ptr %q) {
  store ptr %q, ptr @G
  ret void
}
define i32 @main() {
  %a = alloca i32
  store i32 1, ptr %a
  call void @f(ptr %a, ptr %a)
  call void @ext()
  %v = load i32, ptr %a
  ret i32 %v
}
