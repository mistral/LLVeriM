; P3d F4: globalOk: an integer vector global, align 8 (D-0002: not above the ABI alignment)
@v = global <4 x i32> <i32 1, i32 2, i32 3, i32 4>

define i32 @main() {
  %x = load <4 x i32>, ptr @v, align 8
  %y = add <4 x i32> %x, %x
  store <4 x i32> %y, ptr @v, align 8
  %q = getelementptr inbounds i32, ptr @v, i64 3
  %z = load i32, ptr %q, align 4
  ret i32 %z
}
