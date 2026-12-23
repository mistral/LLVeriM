; UB before the bulk cap: an 8 MiB memset into a 4-byte alloca (the cap's check order, Interp.lean).
define i32 @main() {
  %p = alloca i32, align 4
  call void @llvm.memset.p0.i64(ptr %p, i8 1, i64 8388608, i1 false)
  ret i32 0
}
declare void @llvm.memset.p0.i64(ptr, i8, i64, i1)
