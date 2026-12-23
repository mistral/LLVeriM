; Control of calls/t9.ll: the byval copy from a memory(read) caller (t9: memory(none)).
define i32 @g(ptr byval(i32) align 4 %q) {
  %v = load i32, ptr %q
  ret i32 %v
}
define i32 @f(ptr %p) memory(read) {
  %v = call i32 @g(ptr byval(i32) align 4 %p)
  ret i32 %v
}
define i32 @main() {
  %a = alloca i32
  store i32 7, ptr %a
  %v = call i32 @f(ptr %a)
  ret i32 %v
}
