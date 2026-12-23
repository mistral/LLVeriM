; Control of calls/byval_capt.ll: the byval copy of main's own pointer, not the kept copy.
@gp = global ptr null
define i64 @take(ptr byval(i64) align 8 %c) noinline {
  %v = load i64, ptr %c, align 8
  ret i64 %v
}
define void @f(ptr captures(none) %p) noinline {
  store ptr %p, ptr @gp, align 8
  ret void
}
define i32 @main() {
  %a = alloca i64, align 8
  store i64 5, ptr %a, align 8
  call void @f(ptr %a)
  %q = load ptr, ptr @gp, align 8
  %r = call i64 @take(ptr byval(i64) align 8 %a)
  %t = trunc i64 %r to i32
  ret i32 %t
}
