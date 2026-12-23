define ptr @f() {
entry:
  %a = alloca i32, align 4
  ret ptr %a
}
define i32 @main() {
entry:
  %p = call ptr @f()
  store {} zeroinitializer, ptr %p
  ret i32 0
}
