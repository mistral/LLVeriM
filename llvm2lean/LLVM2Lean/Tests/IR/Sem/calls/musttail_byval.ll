define i64 @take(ptr byval(i64) align 8 %p) {
  %v = load i64, ptr %p, align 8
  store i64 0, ptr %p, align 8
  ret i64 %v
}
define i64 @fwd(ptr byval(i64) align 8 %x) {
  %r = musttail call i64 @take(ptr byval(i64) align 8 %x)
  ret i64 %r
}
define i32 @main() {
  %a = alloca i64, align 8
  store i64 4, ptr %a, align 8
  %r = call i64 @fwd(ptr byval(i64) align 8 %a)
  %v = load i64, ptr %a, align 8
  %s = add i64 %r, %v
  %t = trunc i64 %s to i32
  ret i32 %t
}
