; memory(write): @f's read of @g before any write is poison for that read only; memory keeps the
; byte ("Only writes to the location are observable outside the function call", LangRef `memory`),
; so main reads @g's 7 after the call: 1.
@g = global i32 7
define i32 @f() memory(write) {
  %v = load i32, ptr @g
  ret i32 %v
}
define i32 @main() {
  %v = call i32 @f()
  %w = load i32, ptr @g
  %c = icmp eq i32 %w, 7
  br i1 %c, label %y, label %n
y:
  ret i32 1
n:
  ret i32 0
}
