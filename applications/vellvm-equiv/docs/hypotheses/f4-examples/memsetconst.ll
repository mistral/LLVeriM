@c = constant [4 x i8] zeroinitializer
declare void @llvm.memset.p0.i64(ptr, i8, i64, i1)

define i32 @main() {
  call void @llvm.memset.p0.i64(ptr @c, i8 7, i64 4, i1 false)
  ret i32 0
}
