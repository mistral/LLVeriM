define void @w(ptr %p) {
  store i32 1, ptr %p, align 4
  ret void
}

define i32 @main() {
  %a = alloca i32, align 4
  store i32 3, ptr %a, align 4
  call void @w(ptr %a)
  %v = load i32, ptr %a, align 4
  ret i32 %v
}
