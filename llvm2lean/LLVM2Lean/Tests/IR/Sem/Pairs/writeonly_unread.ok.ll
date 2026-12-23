; writeonly ("understood in the same way as the memory(write) attribute", LangRef): @f's load
; through the parameter before any write is poison for that load only; main's alloca keeps its 4.
define i32 @f(ptr writeonly %p) {
  %v = load i32, ptr %p
  ret i32 %v
}
define i32 @main() {
  %a = alloca i32
  store i32 4, ptr %a
  %r = call i32 @f(ptr %a)
  %v = load i32, ptr %a
  ret i32 %v
}
