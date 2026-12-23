; P3d F6: the difference of two ptrtoint's in one object (address-independent)
define i32 @main() {
entry:
  %p = alloca [8 x i32]
  %a = getelementptr [8 x i32], ptr %p, i64 0, i64 6
  %i = ptrtoint ptr %a to i64
  %j = ptrtoint ptr %p to i64
  %d = sub i64 %i, %j
  %r = trunc i64 %d to i32
  ret i32 %r
}
