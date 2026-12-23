; `unsupported`: free of a pointer without provenance (inttoptr 4096), Mem.noprovFree (the block it
; is based on is not tracked); llubi: UB, freeing a pointer with nullary provenance.
define i32 @main() {
  %p = inttoptr i64 4096 to ptr
  call void @free(ptr %p)
  ret i32 0
}
declare void @free(ptr)
