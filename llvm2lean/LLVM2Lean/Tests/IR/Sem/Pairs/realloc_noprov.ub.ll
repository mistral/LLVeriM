; realloc of a pointer without provenance (inttoptr): `unsupported` (Mem.noprovFree): it may be
; based on a malloc block, which the model does not track through integers.
define i32 @main() {
  %p = inttoptr i64 4096 to ptr
  %q = call ptr @realloc(ptr %p, i64 8)
  ret i32 0
}
declare ptr @realloc(ptr, i64)
