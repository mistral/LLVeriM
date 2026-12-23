; P3d F4: llvm.memcpy between two stack arrays, then one copied byte loaded back
declare void @llvm.memcpy.p0.p0.i64(ptr, ptr, i64, i1)

define i32 @main() {
  %s = alloca [4 x i8], align 1
  %d = alloca [4 x i8], align 1
  %s2 = getelementptr [4 x i8], ptr %s, i64 0, i64 2
  store i8 5, ptr %s2, align 1
  call void @llvm.memcpy.p0.p0.i64(ptr %d, ptr %s, i64 4, i1 false)
  %p = getelementptr [4 x i8], ptr %d, i64 0, i64 2
  %b = load i8, ptr %p, align 1
  %r = zext i8 %b to i32
  ret i32 %r
}
