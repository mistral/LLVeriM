; unsupported (skip-ours): an 8 MiB block passed to an external function; its escape scan exceeds SemCfg.bulkLimit (4 MiB), Mem.closeFrom; llubi does not run unknown externals (skip-oracle).
define i32 @main() {
  %p = call ptr @malloc(i64 8388608)
  call void @ext(ptr %p)
  ret i32 0
}
declare ptr @malloc(i64)
declare void @ext(ptr)
