; As `c47`, the `byval` copy `f`'s, passed to `mid` as a plain argument.
; CLANG: yes
; LangRef c46feed:1535-1538 (noalias on a return value). Ours: unsupported.
; PASSES: gvn
@gp = global ptr null
define noalias ptr @h() noinline {
  %r = load ptr, ptr @gp
  ret ptr %r
}
define i32 @mid(ptr %q) noinline {
  store ptr %q, ptr @gp
  %p = call ptr @h()
  store i32 1, ptr %q
  store i32 2, ptr %p
  %v = load i32, ptr %q
  ret i32 %v
}
define i32 @f(ptr byval(i32) align 4 %x) noinline {
  %r = call i32 @mid(ptr %x)
  ret i32 %r
}
define i32 @main() {
  %a = alloca i32
  store i32 0, ptr %a
  %r = call i32 @f(ptr byval(i32) align 4 %a)
  ret i32 %r
}
