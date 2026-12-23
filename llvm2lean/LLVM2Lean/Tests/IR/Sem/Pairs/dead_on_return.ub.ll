; dead_on_return (LangRef "Parameter Attributes"): @dtor writes through the parameter and
; returns, so the memory is poison afterwards; main branches on it.
define void @dtor(ptr dead_on_return %p) {
  store i32 0, ptr %p, align 4
  ret void
}
define i32 @main() {
  %o = alloca [2 x i32], align 4
  store i32 9, ptr %o, align 4
  call void @dtor(ptr %o)
  %v = load i32, ptr %o, align 4
  %c = icmp eq i32 %v, 0
  br i1 %c, label %y, label %n
y:
  ret i32 1
n:
  ret i32 2
}
