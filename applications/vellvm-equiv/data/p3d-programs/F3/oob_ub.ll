; P3d F3: instrF3: getelementptr without inbounds, then an out-of-bounds load (UB on both sides)
define i32 @main() {
  %p = alloca i32, align 8
  %q = getelementptr i32, ptr %p, i64 4
  %x = load i32, ptr %q, align 4
  ret i32 %x
}
