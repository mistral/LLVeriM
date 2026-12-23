; P3d F4: llvm.memset of an i8 on a stack array, then one byte loaded back
declare void @llvm.memset.p0.i64(ptr, i8, i64, i1)

define i32 @main() {
  %a = alloca [4 x i8], align 1
  call void @llvm.memset.p0.i64(ptr %a, i8 7, i64 4, i1 false)
  %p = getelementptr [4 x i8], ptr %a, i64 0, i64 2
  %b = load i8, ptr %p, align 1
  %r = zext i8 %b to i32
  ret i32 %r
}
