; useafterfree.ll (llvm2lean corpus stage0/fidelity) with `align 4` on the store and the load,
; so that F4's `align_missing` clause no longer excludes it. The .v.ast is `vast.py`'s dump of
; this file.
declare ptr @malloc(i64)
declare void @free(ptr)
define i32 @main() {
entry:
  %p = call ptr @malloc(i64 4)
  store i32 9, ptr %p, align 4
  call void @free(ptr %p)
  %v = load i32, ptr %p, align 4
  ret i32 %v
}
