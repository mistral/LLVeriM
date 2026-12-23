; readnone: the parameter is only compared, never dereferenced.
define i32 @f(ptr readnone %p) {
  %c = icmp eq ptr %p, null
  %z = zext i1 %c to i32
  ret i32 %z
}
define i32 @main() {
  %a = alloca i32
  store i32 4, ptr %a
  %r = call i32 @f(ptr %a)
  %v = load i32, ptr %a
  %s = add i32 %r, %v
  ret i32 %s
}
