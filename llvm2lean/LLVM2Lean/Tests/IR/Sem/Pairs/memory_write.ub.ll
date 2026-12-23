; memory(write): @f reads a global before writing it, which reads poison (LangRef `memory`), and
; branches on it.
@g = global i32 7
define i32 @f() memory(write) {
  %v = load i32, ptr @g
  %c = icmp eq i32 %v, 7
  br i1 %c, label %y, label %n
y:
  ret i32 1
n:
  ret i32 0
}
define i32 @main() {
  %r = call i32 @f()
  ret i32 %r
}
