; P3d F3: instrF3: an i32 store read back as i8 (byte-level memory)
define i32 @main() {
  %p = alloca i32, align 8
  store i32 305419896, ptr %p, align 4
  %q = getelementptr inbounds i8, ptr %p, i64 1
  %b = load i8, ptr %q, align 1
  %r = zext i8 %b to i32
  ret i32 %r
}
