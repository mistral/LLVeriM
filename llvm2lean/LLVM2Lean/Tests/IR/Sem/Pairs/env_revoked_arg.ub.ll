; `@f` stores its `captures(none)` parameter in `main`'s private slot; after `@f` returned, `main`
; hands the copy to `@ext`, whose own parameter is `captures(none)` and which may access through it.
declare void @ext(ptr captures(none))
define void @f(ptr captures(none) %p, ptr %slot) {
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
