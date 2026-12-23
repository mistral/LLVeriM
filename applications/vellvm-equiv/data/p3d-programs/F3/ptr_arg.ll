; P3d F3: tyOk 3: ptr passed to a defined function that loads and stores through it
define void @inc(ptr %p) {
  %x = load i32, ptr %p, align 4
  %y = add i32 %x, 5
  store i32 %y, ptr %p, align 4
  ret void
}

define i32 @main() {
  %p = alloca i32, align 8
  store i32 10, ptr %p, align 4
  call void @inc(ptr %p)
  call void @inc(ptr %p)
  %r = load i32, ptr %p, align 4
  ret i32 %r
}
