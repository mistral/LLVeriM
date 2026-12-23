@g = global i32 7
@p = global ptr @g

declare i32 @putchar(i32)

declare void @llvm.memset.p0.i64(ptr, i8, i64, i1)

define i32 @main() {
  %v = load i32, ptr @g, align 4
  %c = call i32 @putchar(i32 %v)
  ret i32 0
}
