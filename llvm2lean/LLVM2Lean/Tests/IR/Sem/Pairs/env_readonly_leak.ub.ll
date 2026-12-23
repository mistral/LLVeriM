; `@f`'s `readonly` parameter reaches the environment through memory (`@G`) before an unrelated
; external call writes its block: the write may go through that pointer.
@G = global ptr null
declare void @ext()
define void @f(ptr readonly %p) {
  store ptr %p, ptr @G
  call void @ext()
  ret void
}
define i32 @main() {
  %a = alloca i32
  store i32 1, ptr %a
  call void @f(ptr %a)
  %v = load i32, ptr %a
  ret i32 %v
}
