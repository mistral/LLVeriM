; memory(argmem: read): @f writes through its pointer argument (argument memory).
define void @f(ptr %p) memory(argmem: read) {
  store i32 1, ptr %p
  ret void
}
define i32 @main() {
  %a = alloca i32
  store i32 6, ptr %a
  call void @f(ptr %a)
  %v = load i32, ptr %a
  ret i32 %v
}
