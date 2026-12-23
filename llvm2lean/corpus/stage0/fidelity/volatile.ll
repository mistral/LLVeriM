; Volatile loads and stores of 1, 2, 4 and 8 natural bytes: each runs as the plain access; exit
; status 42.
define i32 @main() {
entry:
  %b = alloca i8, align 1
  %h = alloca i16, align 2
  %w = alloca i32, align 4
  %q = alloca i64, align 8
  store volatile i8 1, ptr %b, align 1
  store volatile i16 2, ptr %h, align 2
  store volatile i32 3, ptr %w, align 4
  store volatile i64 4, ptr %q, align 8
  %vb = load volatile i8, ptr %b, align 1
  %vh = load volatile i16, ptr %h, align 2
  %vw = load volatile i32, ptr %w, align 4
  %vq = load volatile i64, ptr %q, align 8
  %eb = zext i8 %vb to i32
  %eh = zext i16 %vh to i32
  %eq = trunc i64 %vq to i32
  %s1 = add i32 %eb, %eh
  %s2 = add i32 %s1, %vw
  %s3 = add i32 %s2, %eq
  %res = add i32 %s3, 32
  ret i32 %res
}
