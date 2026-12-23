define i64 @take(ptr byval(i64) %c) noinline {
  %v = load i64, ptr %c, align 8
  ret i64 %v
}
define i32 @main() {
  %a = alloca [16 x i8], align 8
  %p = getelementptr inbounds i8, ptr %a, i64 1
  store i64 4, ptr %p, align 1
  %r = call i64 @take(ptr byval(i64) %p)
  %t = trunc i64 %r to i32
  ret i32 %t
}
