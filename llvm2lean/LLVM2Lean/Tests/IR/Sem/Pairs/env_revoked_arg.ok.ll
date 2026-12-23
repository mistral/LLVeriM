; Control: `@f`'s parameter keeps its rights after the call.
declare void @ext(ptr captures(none))
define void @f(ptr %p, ptr %slot) {
  store ptr %p, ptr %slot
  ret void
}
define i32 @main() {
  %a = alloca i32
  %slot = alloca ptr
  store i32 1, ptr %a
  call void @f(ptr %a, ptr %slot)
  %q = load ptr, ptr %slot
  call void @ext(ptr %q)
  %v = load i32, ptr %a
  ret i32 %v
}
