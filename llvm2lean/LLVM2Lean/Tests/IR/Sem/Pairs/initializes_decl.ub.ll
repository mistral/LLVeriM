; initializes on a declaration: the environment leaves the bytes it does not write undef
; (poison here); the zero environment writes none, and main branches on the byte.
declare void @ext(ptr initializes((0, 4)))
define i32 @main() {
  %a = alloca i32, align 4
  store i32 7, ptr %a, align 4
  call void @ext(ptr %a)
  %v = load i32, ptr %a, align 4
  %c = icmp eq i32 %v, 7
  br i1 %c, label %y, label %n
y:
  ret i32 1
n:
  ret i32 0
}
