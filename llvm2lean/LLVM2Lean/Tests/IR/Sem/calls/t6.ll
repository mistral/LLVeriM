@vt = constant [4 x i64] [i64 10, i64 20, i64 30, i64 40]
define i32 @main() {
  %p = getelementptr i8, ptr getelementptr inrange(-8, 16) (i8, ptr @vt, i64 -8), i64 8
  %v = load i64, ptr %p
  %r = trunc i64 %v to i32
  ret i32 %r
}
