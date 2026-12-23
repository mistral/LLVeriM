; uaf_aligned.ll with the load's address replaced by the constant `null`. The .v.ast is
; `vast.py`'s dump of this file.
declare ptr @malloc(i64)
declare void @free(ptr)
define i32 @main() {
entry:
  %p = call ptr @malloc(i64 4)
  store i32 9, ptr %p, align 4
  call void @free(ptr %p)
  %v = load i32, ptr null, align 4
  ret i32 %v
}
