define void @put(ptr %out, ptr %x) {
  store ptr %x, ptr %out, align 8
  ret void
}

define i32 @get(ptr %slot) {
  %p = load ptr, ptr %slot, align 8
  %v = load i32, ptr %p, align 4
  ret i32 %v
}

define i32 @main(i32 %argc, ptr %argv) {
  %x = alloca i32, align 4
  %slot = alloca ptr, align 8
  store i32 %argc, ptr %x, align 4
  call void @put(ptr %slot, ptr %x)
  %v = call i32 @get(ptr %slot)
  ret i32 %v
}
