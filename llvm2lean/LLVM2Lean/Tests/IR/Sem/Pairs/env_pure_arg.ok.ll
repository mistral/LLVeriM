; Control (the shape Clang -O1 gives a C `pure` function): `@h` is `memory(read)`, so
; it cannot store the pointer and keeps nothing; `@w` writing `%a` is not through `%p`.
declare i32 @h(ptr) memory(read) nounwind willreturn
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
