; unsupported (skip-ours): an 8 MiB memset above SemCfg.bulkLimit (4 MiB); llubi returns 1.
define i32 @main() {
  %p = call ptr @malloc(i64 8388608)
  call void @llvm.memset.p0.i64(ptr %p, i8 1, i64 8388608, i1 false)
  %x = load i8, ptr %p
  %r = zext i8 %x to i32
  ret i32 %r
}
declare ptr @malloc(i64)
declare void @llvm.memset.p0.i64(ptr, i8, i64, i1)
