; Control of calls/byval_mem.ll: the copying caller is memory(read) (byval_mem: memory(none)).
@g = global i64 1
define i64 @take(ptr byval(i64) align 8 %c) noinline {
  %v = load i64, ptr %c, align 8
  ret i64 %v
}
define i64 @f() noinline memory(read) {
  %r = call i64 @take(ptr byval(i64) align 8 @g)
  ret i64 %r
}
define i32 @main() {
  store i64 1, ptr @g, align 8
  %a = call i64 @f()
  store i64 2, ptr @g, align 8
  %b = call i64 @f()
  %s = add i64 %a, %b
  %t = trunc i64 %s to i32
  ret i32 %t
}
