; inrange: a load 8 bytes before the getelementptr, inside the window [8, 24) of @vt.
@vt = constant [4 x i64] [i64 10, i64 20, i64 30, i64 40]
define i32 @main() {
  %q = getelementptr i8, ptr getelementptr inbounds inrange(-8, 8) (i8, ptr @vt, i64 16), i64 -8
  %w = load i64, ptr %q
  %r = trunc i64 %w to i32
  ret i32 %r
}
