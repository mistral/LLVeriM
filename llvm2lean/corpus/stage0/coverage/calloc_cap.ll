; unsupported (skip-ours): calloc of 8 MiB, above SemCfg.bulkLimit (4 MiB), Libc.bulkGuard; llubi returns 0.
define i32 @main() {
  %p = call ptr @calloc(i64 8388608, i64 1)
  call void @free(ptr %p)
  ret i32 0
}
declare ptr @calloc(i64, i64)
declare void @free(ptr)
