%P = type { i32, i32 }
define void @dtor(ptr dead_on_unwind dead_on_return(4) %p) {
  store i32 0, ptr %p, align 4
  ret void
}
define i32 @main() {
  %s = alloca %P, align 4
  store i32 5, ptr %s, align 4
  %q = getelementptr inbounds i8, ptr %s, i64 4
  store i32 6, ptr %q, align 4
  call void @dtor(ptr %q)
  %v = load i32, ptr %s, align 4
  %c = icmp eq i32 %v, 5
  br i1 %c, label %t, label %e
t:
  ret i32 5
e:
  ret i32 1
}
