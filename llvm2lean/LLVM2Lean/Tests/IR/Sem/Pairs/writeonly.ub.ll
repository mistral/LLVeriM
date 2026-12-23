; writeonly (LangRef "Parameter Attributes"): a load through the parameter before any write
; (LangRef: poison; @f branches on it).
define i32 @f(ptr writeonly %p) {
  %v = load i32, ptr %p
  %c = icmp eq i32 %v, 4
  br i1 %c, label %y, label %n
y:
  ret i32 1
n:
  ret i32 0
}
define i32 @main() {
  %a = alloca i32
  store i32 4, ptr %a
  %r = call i32 @f(ptr %a)
  ret i32 %r
}
