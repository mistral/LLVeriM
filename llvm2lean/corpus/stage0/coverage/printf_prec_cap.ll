; unsupported (skip-ours): a printf precision of 5,000,000, above SemCfg.bulkLimit (4 MiB), Libc.format; llubi rejects any precision (skip-oracle).
@.fmt = private unnamed_addr constant [11 x i8] c"%.5000000d\00"
define i32 @main() {
  %r = call i32 (ptr, ...) @printf(ptr @.fmt, i32 1)
  ret i32 0
}
declare i32 @printf(ptr, ...)
