; A callee called with `tail` loads from its caller's own `byval` parameter, which it reaches
; through a global; the caller writes it before the call and again after it.
; CLANG: yes
; LangRef c46feed:14193-14195: the callee does not access the caller's "byval arguments". Ours: unsupported.
; PASSES: dse
@gp = global ptr null
define i32 @g() noinline {
  %p = load ptr, ptr @gp
  %v = load i32, ptr %p
  ret i32 %v
}
define i32 @f(ptr byval(i32) align 4 %x) noinline {
  store ptr %x, ptr @gp
  store i32 42, ptr %x
  %r = tail call i32 @g()
  store i32 0, ptr %x
  ret i32 %r
}
define i32 @main() {
  %a = alloca i32
  store i32 1, ptr %a
  %r = call i32 @f(ptr byval(i32) align 4 %a)
  ret i32 %r
}
