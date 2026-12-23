; Control of calls/byval_init.ll: @f stores its initializes range before the byval copy reads it.
define i64 @take(ptr byval(i64) align 8 %c) noinline {
  %v = load i64, ptr %c, align 8
  ret i64 %v
}
define i64 @f(ptr initializes((0, 8)) %p) noinline {
  store i64 5, ptr %p, align 8
  %r = call i64 @take(ptr byval(i64) align 8 %p)
  ret i64 %r
}
define i32 @main() {
  %a = alloca i64, align 8
  store i64 0, ptr %a, align 8
  %r = call i64 @f(ptr %a)
  %c = icmp eq i64 %r, 5
  br i1 %c, label %t, label %e
t:
  ret i32 1
e:
  ret i32 2
}
