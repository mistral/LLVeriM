; byval alignment: the source alloca is 8-aligned.
define i32 @g(ptr byval(i32) align 8 %p) {
  %v = load i32, ptr %p, align 8
  ret i32 %v
}
define i32 @main() {
  %a = alloca i32, align 8
  store i32 7, ptr %a, align 4
  %r = call i32 @g(ptr byval(i32) align 8 %a)
  ret i32 %r
}
