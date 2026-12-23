; Control of calls/t9c.ll: the byval copy of main's own pointer, not the kept copy.
@keep = global ptr null
define i32 @g(ptr byval(i32) align 4 %q) {
  %v = load i32, ptr %q
  ret i32 %v
}
define void @esc(ptr captures(none) %p) {
  store ptr %p, ptr @keep
  ret void
}
define i32 @main() {
  %a = alloca i32
  store i32 7, ptr %a
  call void @esc(ptr %a)
  %k = load ptr, ptr @keep
  %v = call i32 @g(ptr byval(i32) align 4 %a)
  ret i32 %v
}
