; `@h` may write memory, so it may keep the pointer to `%a` that `@f2`'s `readonly` parameter gives
; it; `@w` then writes `%a`, possibly through that copy.
declare i32 @h(ptr)
declare void @w()
define i32 @f2(ptr readonly %p) {
  %r = call i32 @h(ptr %p)
  call void @w()
  ret i32 %r
}
define i32 @main() {
  %a = alloca i32
  store i32 1, ptr %a
  %r = call i32 @f2(ptr %a)
  %v = load i32, ptr %a
  ret i32 %v
}
