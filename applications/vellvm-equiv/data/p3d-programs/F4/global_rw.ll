; P3d F4: globalOk: a scalar global loaded and stored
@g = global i32 5

define i32 @main() {
  %x = load i32, ptr @g, align 4
  %y = mul i32 %x, 3
  store i32 %y, ptr @g, align 4
  %z = load i32, ptr @g, align 4
  ret i32 %z
}
