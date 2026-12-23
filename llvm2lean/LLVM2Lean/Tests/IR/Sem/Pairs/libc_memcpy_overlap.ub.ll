; The C function memcpy with overlapping ranges, one byte apart (C17 7.24.2.1p2; Libc.exec).
define i32 @main() {
  %a = alloca [8 x i8], align 4
  store i32 7, ptr %a, align 4
  %d = getelementptr i8, ptr %a, i64 1
  %r = call ptr @memcpy(ptr %d, ptr %a, i64 4)
  %x = load i32, ptr %d, align 1
  ret i32 0
}
declare ptr @memcpy(ptr, ptr, i64)
