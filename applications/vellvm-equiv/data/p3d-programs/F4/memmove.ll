; P3d F4: llvm.memmove with overlapping ranges in one stack array (defined), then a moved byte loaded
declare void @llvm.memmove.p0.p0.i64(ptr, ptr, i64, i1)

define i32 @main() {
  %a = alloca [4 x i8], align 1
  store i8 3, ptr %a, align 1
  %a1 = getelementptr [4 x i8], ptr %a, i64 0, i64 1
  call void @llvm.memmove.p0.p0.i64(ptr %a1, ptr %a, i64 3, i1 false)
  %b = load i8, ptr %a1, align 1
  %r = zext i8 %b to i32
  ret i32 %r
}
