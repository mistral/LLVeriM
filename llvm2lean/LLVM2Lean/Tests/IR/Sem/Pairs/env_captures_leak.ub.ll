; `@f` stores its `captures(none)` parameter in `@G`; after `@f` returned, the environment may
; access `%a` through that copy.
@G = global ptr null
declare void @ext()
define void @f(ptr captures(none) %p) {
  store ptr %p, ptr @G
  ret void
}
define i32 @main() {
  %a = alloca i32
  store i32 1, ptr %a
  call void @f(ptr %a)
  call void @ext()
  %v = load i32, ptr %a
  ret i32 %v
}
