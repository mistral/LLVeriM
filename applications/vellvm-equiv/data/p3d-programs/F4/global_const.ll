; P3d F4: globalOk: a constant global of i16 elements
@k = constant [4 x i16] [i16 3, i16 5, i16 7, i16 11]

define i32 @main() {
  %q = getelementptr inbounds [4 x i16], ptr @k, i64 0, i64 3
  %x = load i16, ptr %q, align 2
  %r = sext i16 %x to i32
  ret i32 %r
}
