; dead_on_return(4): only the first 4 bytes from the pointer die; the second field stays.
define void @dtor(ptr dead_on_return(4) %p) {
  store i32 0, ptr %p, align 4
  ret void
}
define i32 @main() {
  %o = alloca [2 x i32], align 4
  %b = getelementptr inbounds i8, ptr %o, i64 4
  store i32 9, ptr %b, align 4
  call void @dtor(ptr %o)
  %v = load i32, ptr %b, align 4
  %c = icmp eq i32 %v, 9
  br i1 %c, label %y, label %n
y:
  ret i32 9
n:
  ret i32 0
}
