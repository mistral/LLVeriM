define i32 @main() {
  %q = getelementptr i8, ptr null, i64 -1
  %a = ptrtoint ptr %q to i128
  %s = lshr i128 %a, 64
  %r = trunc i128 %s to i32
  ret i32 %r
}
