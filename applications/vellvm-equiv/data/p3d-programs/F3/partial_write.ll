; P3d F3: instrF3: an i16 store inside an i64 (byteWidth: 8/16/32/64 only)
define i32 @main() {
  %p = alloca i64, align 8
  store i64 0, ptr %p, align 8
  %q = getelementptr inbounds i8, ptr %p, i64 4
  store i16 513, ptr %q, align 2
  %x = load i64, ptr %p, align 8
  %y = lshr i64 %x, 32
  %r = trunc i64 %y to i32
  ret i32 %r
}
