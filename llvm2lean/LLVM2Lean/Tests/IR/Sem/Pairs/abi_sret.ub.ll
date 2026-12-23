; sret on the callee's parameter only (LangRef c46feed:1323-1325, 1463): on x86-64 the callee
; returns the sret pointer in %rax, which the caller does not expect.
define void @g(ptr sret(i32) align 4 %out) {
  store i32 5, ptr %out, align 4
  ret void
}
define i32 @main() {
  %s = alloca i32, align 4
  call void @g(ptr align 4 %s)
  %v = load i32, ptr %s, align 4
  ret i32 %v
}
