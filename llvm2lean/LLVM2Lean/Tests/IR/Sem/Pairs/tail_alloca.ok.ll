; Controls of `tail_alloca.ub.ll`: the same reads where the call is not `tail` (`main`), where the
; caller passes the `alloca` as a `byval` argument and the callee reads its copy (`main2`; LangRef:
; "an alloca or byval argument may be passed to the callee as a byval argument", c46feed:14197-
; 14198), and after the `tail` call returned (`main3`: the reveal clears the mark).
@gp = global ptr null, align 8

define i32 @rd() {
  %p = load ptr, ptr @gp, align 8
  %v = load i32, ptr %p, align 4
  ret i32 %v
}

define i32 @f() {
  %a = alloca i32, align 4
  store ptr %a, ptr @gp, align 8
  store i32 42, ptr %a, align 4
  %r = call i32 @rd()
  ret i32 %r
}

define i32 @main() {
  %r = call i32 @f()
  ret i32 %r
}

define i32 @cp(ptr byval(i32) align 4 %x) {
  %v = load i32, ptr %x, align 4
  ret i32 %v
}

define i32 @main2() {
  %a = alloca i32, align 4
  store i32 7, ptr %a, align 4
  %r = tail call i32 @cp(ptr byval(i32) align 4 %a)
  ret i32 %r
}

define i32 @zero() {
  ret i32 0
}

define i32 @main3() {
  %a = alloca i32, align 4
  store i32 5, ptr %a, align 4
  %z = tail call i32 @zero()
  %v = load i32, ptr %a, align 4
  %r = add i32 %v, %z
  ret i32 %r
}
