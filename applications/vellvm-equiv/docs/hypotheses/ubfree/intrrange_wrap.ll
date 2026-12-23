; G4 (IntrRange64 mutation): a memcpy whose destination wrapped past 2^64 (same bits as %x).
declare void @llvm.memcpy.p0.p0.i64(ptr, ptr, i64, i1)
define i32 @main() {
  %x = alloca i32, align 4
  %w1 = getelementptr i8, ptr %x, i64 -9223372036854775808
  %w = getelementptr i8, ptr %w1, i64 -9223372036854775808
  call void @llvm.memcpy.p0.p0.i64(ptr %w, ptr %x, i64 4, i1 false)
  ret i32 0
}
