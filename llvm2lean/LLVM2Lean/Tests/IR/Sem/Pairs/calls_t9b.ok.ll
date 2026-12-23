; Control of calls/t9b.ll: the byval copy through a readonly parameter (t9b: readnone).
define i32 @g(ptr byval(i32) align 4 %q) {
  %v = load i32, ptr %q
  ret i32 %v
}
define i32 @f(ptr readonly %p) {
  %v = call i32 @g(ptr byval(i32) align 4 %p)
  ret i32 %v
}
define i32 @main() {
  %a = alloca i32
  store i32 7, ptr %a
  %v = call i32 @f(ptr %a)
  ret i32 %v
}
