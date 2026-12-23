; memory(write): @f's read of @g before any write is poison (LangRef `memory`, "Reading the
; location prior to writing it results in a poison value"), and @f returns it; main branches on
; that value. The control branches on main's own load of @g after the call instead.
@g = global i32 7
define i32 @f() memory(write) {
  %v = load i32, ptr @g
  ret i32 %v
}
define i32 @main() {
  %v = call i32 @f()
  %c = icmp eq i32 %v, 7
  br i1 %c, label %y, label %n
y:
  ret i32 1
n:
  ret i32 0
}
