define void @d3(ptr %out, ptr %x) {
  store ptr %x, ptr %out, align 8
  ret void
}

define void @d2(ptr %out, ptr %x) {
  %y = alloca i32, align 4
  store i32 1, ptr %y, align 4
  call void @d3(ptr %out, ptr %x)
  ret void
}

define i32 @d1(ptr %x) {
  %slot = alloca ptr, align 8
  call void @d2(ptr %slot, ptr %x)
  %p = load ptr, ptr %slot, align 8
  %v = load i32, ptr %p, align 4
  ret i32 %v
}

define i32 @d0(i32 %n) {
  %x = alloca i32, align 4
  store i32 %n, ptr %x, align 4
  %r = call i32 @d1(ptr %x)
  ret i32 %r
}

define i32 @main(i32 %argc, ptr %argv) {
  %r = call i32 @d0(i32 %argc)
  ret i32 %r
}
