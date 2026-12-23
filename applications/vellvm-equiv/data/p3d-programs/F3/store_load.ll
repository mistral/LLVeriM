; P3d F3: instrF3 + accessAnnOk: alloca/store/load i32 with explicit align (D-0003)
define i32 @main() {
  %p = alloca i32, align 8
  store i32 41, ptr %p, align 4
  %x = load i32, ptr %p, align 4
  %y = add i32 %x, 1
  ret i32 %y
}
