; initializes on a declaration: without the attribute, the zero environment keeps the bytes.
declare void @ext(ptr)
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
