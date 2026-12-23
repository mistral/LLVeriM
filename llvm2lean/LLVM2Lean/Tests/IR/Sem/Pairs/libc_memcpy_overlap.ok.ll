; The C function memcpy with disjoint ranges: ret 7.
define i32 @main() {
  %a = alloca [8 x i8], align 4
  store i32 7, ptr %a, align 4
  %d = getelementptr i8, ptr %a, i64 4
  %r = call ptr @memcpy(ptr %d, ptr %a, i64 4)
  %x = load i32, ptr %d, align 1
  ret i32 %x
}
declare ptr @memcpy(ptr, ptr, i64)
