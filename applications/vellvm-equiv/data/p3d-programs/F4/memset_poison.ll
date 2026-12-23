; P3d F4: llvm.memset of poison, then an overwrite with an i8 and one byte loaded back
declare void @llvm.memset.p0.i64(ptr, i8, i64, i1)

define i32 @main() {
  %a = alloca [4 x i8], align 1
  call void @llvm.memset.p0.i64(ptr %a, i8 poison, i64 4, i1 false)
  call void @llvm.memset.p0.i64(ptr %a, i8 9, i64 2, i1 false)
  %b = load i8, ptr %a, align 1
  %r = zext i8 %b to i32
  ret i32 %r
}
