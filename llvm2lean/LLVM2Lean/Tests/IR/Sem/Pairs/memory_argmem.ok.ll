; memory(argmem: read): @f only reads through its pointer argument.
define i32 @f(ptr %p) memory(argmem: read) {
  %v = load i32, ptr %p
  ret i32 %v
}
define i32 @main() {
  %a = alloca i32
  store i32 6, ptr %a
  %v = call i32 @f(ptr %a)
  ret i32 %v
}
