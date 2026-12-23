define i32 @main() {
  %a = alloca [4 x i16], align 2
  %r = getelementptr nusw i16, ptr %a, i64 8
  %i = ptrtoint ptr %a to i64
  %j = ptrtoint ptr %r to i64
  %d = sub i64 %j, %i
  %c = icmp eq i64 %d, 16
  br i1 %c, label %t, label %e
t:
  ret i32 1
e:
  ret i32 2
}
